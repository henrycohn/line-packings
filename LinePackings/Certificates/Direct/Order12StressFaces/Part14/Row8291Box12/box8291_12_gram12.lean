module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box12.Bounds

/-! # Gram checks for row 8291 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8291_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram0_right.bind (run row8291Orientation.signs 1 0x5062))).map Grid.toRows)
private def box8291_12_gram12_run0 : Option (Grid 12) := box8291_12_gram12_run0Rows.map Grid.ofRows
private theorem box8291_12_gram12_run0_eq : (box8291_12_gram0_right.bind (run row8291Orientation.signs 1 0x5062)) = box8291_12_gram12_run0 := by decide +kernel

private theorem box8291_12_gram12_run : box8291_12_gram0_right.bind (run row8291Orientation.signs 1 0x5062) = box8291_12_gram12_run0 :=
  box8291_12_gram12_run0_eq

private def box8291_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram12_run0 0 0 0 4 (77618663584213) false).map Grid.toRows)
private def box8291_12_gram12_left : Option (Grid 12) := box8291_12_gram12_leftRows.map Grid.ofRows
private theorem box8291_12_gram12_left_eq : splitChild? row8291Orientation.signs box8291_12_gram12_run0 0 0 0 4 (77618663584213) false = box8291_12_gram12_left := by decide +kernel

private def box8291_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram12_run0 0 0 0 4 (77618663584213) true).map Grid.toRows)
private def box8291_12_gram12_right : Option (Grid 12) := box8291_12_gram12_rightRows.map Grid.ofRows
private theorem box8291_12_gram12_right_eq : splitChild? row8291Orientation.signs box8291_12_gram12_run0 0 0 0 4 (77618663584213) true = box8291_12_gram12_right := by decide +kernel

private theorem box8291_12_gram13_run : box8291_12_gram12_left.bind (run row8291Orientation.signs 0 0x0) = box8291_12_gram12_left :=
  run_from_zero row8291Orientation.signs 0 box8291_12_gram12_left

private def box8291_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram12_left 0 0 0 6 (159407277986785) false).map Grid.toRows)
private def box8291_12_gram13_left : Option (Grid 12) := box8291_12_gram13_leftRows.map Grid.ofRows
private theorem box8291_12_gram13_left_eq : splitChild? row8291Orientation.signs box8291_12_gram12_left 0 0 0 6 (159407277986785) false = box8291_12_gram13_left := by decide +kernel

private def box8291_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram12_left 0 0 0 6 (159407277986785) true).map Grid.toRows)
private def box8291_12_gram13_right : Option (Grid 12) := box8291_12_gram13_rightRows.map Grid.ofRows
private theorem box8291_12_gram13_right_eq : splitChild? row8291Orientation.signs box8291_12_gram12_left 0 0 0 6 (159407277986785) true = box8291_12_gram13_right := by decide +kernel

private theorem box8291_12_gram14_run : box8291_12_gram13_left.bind (run row8291Orientation.signs 0 0x0) = box8291_12_gram13_left :=
  run_from_zero row8291Orientation.signs 0 box8291_12_gram13_left

private def box8291_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram13_left 0 0 0 4 (52103412534335) false).map Grid.toRows)
private def box8291_12_gram14_left : Option (Grid 12) := box8291_12_gram14_leftRows.map Grid.ofRows
private theorem box8291_12_gram14_left_eq : splitChild? row8291Orientation.signs box8291_12_gram13_left 0 0 0 4 (52103412534335) false = box8291_12_gram14_left := by decide +kernel

private def box8291_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram13_left 0 0 0 4 (52103412534335) true).map Grid.toRows)
private def box8291_12_gram14_right : Option (Grid 12) := box8291_12_gram14_rightRows.map Grid.ofRows
private theorem box8291_12_gram14_right_eq : splitChild? row8291Orientation.signs box8291_12_gram13_left 0 0 0 4 (52103412534335) true = box8291_12_gram14_right := by decide +kernel

private def box8291_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram14_left.bind (run row8291Orientation.signs 2 0x70319041))).map Grid.toRows)
private def box8291_12_gram15_run0 : Option (Grid 12) := box8291_12_gram15_run0Rows.map Grid.ofRows
private theorem box8291_12_gram15_run0_eq : (box8291_12_gram14_left.bind (run row8291Orientation.signs 2 0x70319041)) = box8291_12_gram15_run0 := by decide +kernel

private theorem box8291_12_gram15_run : box8291_12_gram14_left.bind (run row8291Orientation.signs 2 0x70319041) = box8291_12_gram15_run0 :=
  box8291_12_gram15_run0_eq

private def box8291_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram15_run0 0 0 0 6 (137270758569730) false).map Grid.toRows)
private def box8291_12_gram15_left : Option (Grid 12) := box8291_12_gram15_leftRows.map Grid.ofRows
private theorem box8291_12_gram15_left_eq : splitChild? row8291Orientation.signs box8291_12_gram15_run0 0 0 0 6 (137270758569730) false = box8291_12_gram15_left := by decide +kernel

private def box8291_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram15_run0 0 0 0 6 (137270758569730) true).map Grid.toRows)
private def box8291_12_gram15_right : Option (Grid 12) := box8291_12_gram15_rightRows.map Grid.ofRows
private theorem box8291_12_gram15_right_eq : splitChild? row8291Orientation.signs box8291_12_gram15_run0 0 0 0 6 (137270758569730) true = box8291_12_gram15_right := by decide +kernel

private def box8291_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram15_left.bind (run row8291Orientation.signs 4 0x80a6a064a0969064))).map Grid.toRows)
private def box8291_12_gram16_run0 : Option (Grid 12) := box8291_12_gram16_run0Rows.map Grid.ofRows
private theorem box8291_12_gram16_run0_eq : (box8291_12_gram15_left.bind (run row8291Orientation.signs 4 0x80a6a064a0969064)) = box8291_12_gram16_run0 := by decide +kernel

private theorem box8291_12_gram16_run : box8291_12_gram15_left.bind (run row8291Orientation.signs 4 0x80a6a064a0969064) = box8291_12_gram16_run0 :=
  box8291_12_gram16_run0_eq

private def box8291_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram16_run0 0 0 0 4 (39345787009396) false).map Grid.toRows)
private def box8291_12_gram16_left : Option (Grid 12) := box8291_12_gram16_leftRows.map Grid.ofRows
private theorem box8291_12_gram16_left_eq : splitChild? row8291Orientation.signs box8291_12_gram16_run0 0 0 0 4 (39345787009396) false = box8291_12_gram16_left := by decide +kernel

private def box8291_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram16_run0 0 0 0 4 (39345787009396) true).map Grid.toRows)
private def box8291_12_gram16_right : Option (Grid 12) := box8291_12_gram16_rightRows.map Grid.ofRows
private theorem box8291_12_gram16_right_eq : splitChild? row8291Orientation.signs box8291_12_gram16_run0 0 0 0 4 (39345787009396) true = box8291_12_gram16_right := by decide +kernel

private def box8291_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram16_left.bind (run row8291Orientation.signs 31 0x605265a050a885b780a6a0766074a764876470437640754074a974b850a254a087a976a9a28650a27690a74082407096a286a06490647043426082404310))).map Grid.toRows)
private def box8291_12_gram17_run0 : Option (Grid 12) := box8291_12_gram17_run0Rows.map Grid.ofRows
private theorem box8291_12_gram17_run0_eq : (box8291_12_gram16_left.bind (run row8291Orientation.signs 31 0x605265a050a885b780a6a0766074a764876470437640754074a974b850a254a087a976a9a28650a27690a74082407096a286a06490647043426082404310)) = box8291_12_gram17_run0 := by decide +kernel

private theorem box8291_12_gram17_run : box8291_12_gram16_left.bind (run row8291Orientation.signs 31 0x605265a050a885b780a6a0766074a764876470437640754074a974b850a254a087a976a9a28650a27690a74082407096a286a06490647043426082404310) = box8291_12_gram17_run0 :=
  box8291_12_gram17_run0_eq

def box8291_12_gram17 : Tree 12 := .close 31 0x605265a050a885b780a6a0766074a764876470437640754074a974b850a254a087a976a9a28650a27690a74082407096a286a06490647043426082404310
private theorem box8291_12_gram17_checked : box8291_12_gram17.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box8291_12_gram17_run (by decide +kernel)

private def box8291_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram16_right.bind (run row8291Orientation.signs 29 0x70647043437276a974a974b84286827672a576a0a78076808740754082407240723054a8a2868294704350429261a04180418540324021404310))).map Grid.toRows)
private def box8291_12_gram18_run0 : Option (Grid 12) := box8291_12_gram18_run0Rows.map Grid.ofRows
private theorem box8291_12_gram18_run0_eq : (box8291_12_gram16_right.bind (run row8291Orientation.signs 29 0x70647043437276a974a974b84286827672a576a0a78076808740754082407240723054a8a2868294704350429261a04180418540324021404310)) = box8291_12_gram18_run0 := by decide +kernel

private theorem box8291_12_gram18_run : box8291_12_gram16_right.bind (run row8291Orientation.signs 29 0x70647043437276a974a974b84286827672a576a0a78076808740754082407240723054a8a2868294704350429261a04180418540324021404310) = box8291_12_gram18_run0 :=
  box8291_12_gram18_run0_eq

def box8291_12_gram18 : Tree 12 := .close 29 0x70647043437276a974a974b84286827672a576a0a78076808740754082407240723054a8a2868294704350429261a04180418540324021404310
private theorem box8291_12_gram18_checked : box8291_12_gram18.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box8291_12_gram18_run (by decide +kernel)

def box8291_12_gram16 : Tree 12 := .split 4 0x80a6a064a0969064 0 4 (39345787009396) box8291_12_gram17 box8291_12_gram18
private theorem box8291_12_gram16_checked : box8291_12_gram16.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box8291_12_gram16_run box8291_12_gram16_left_eq box8291_12_gram16_right_eq box8291_12_gram17_checked box8291_12_gram18_checked

private def box8291_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram15_right.bind (run row8291Orientation.signs 3 0x80a6a0645062))).map Grid.toRows)
private def box8291_12_gram19_run0 : Option (Grid 12) := box8291_12_gram19_run0Rows.map Grid.ofRows
private theorem box8291_12_gram19_run0_eq : (box8291_12_gram15_right.bind (run row8291Orientation.signs 3 0x80a6a0645062)) = box8291_12_gram19_run0 := by decide +kernel

private theorem box8291_12_gram19_run : box8291_12_gram15_right.bind (run row8291Orientation.signs 3 0x80a6a0645062) = box8291_12_gram19_run0 :=
  box8291_12_gram19_run0_eq

private def box8291_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram19_run0 0 0 0 4 (39345787009396) false).map Grid.toRows)
private def box8291_12_gram19_left : Option (Grid 12) := box8291_12_gram19_leftRows.map Grid.ofRows
private theorem box8291_12_gram19_left_eq : splitChild? row8291Orientation.signs box8291_12_gram19_run0 0 0 0 4 (39345787009396) false = box8291_12_gram19_left := by decide +kernel

private def box8291_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram19_run0 0 0 0 4 (39345787009396) true).map Grid.toRows)
private def box8291_12_gram19_right : Option (Grid 12) := box8291_12_gram19_rightRows.map Grid.ofRows
private theorem box8291_12_gram19_right_eq : splitChild? row8291Orientation.signs box8291_12_gram19_run0 0 0 0 4 (39345787009396) true = box8291_12_gram19_right := by decide +kernel

private def box8291_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram19_left.bind (run row8291Orientation.signs 9 0x82408062824072307043a041804132404310))).map Grid.toRows)
private def box8291_12_gram20_run0 : Option (Grid 12) := box8291_12_gram20_run0Rows.map Grid.ofRows
private theorem box8291_12_gram20_run0_eq : (box8291_12_gram19_left.bind (run row8291Orientation.signs 9 0x82408062824072307043a041804132404310)) = box8291_12_gram20_run0 := by decide +kernel

private theorem box8291_12_gram20_run : box8291_12_gram19_left.bind (run row8291Orientation.signs 9 0x82408062824072307043a041804132404310) = box8291_12_gram20_run0 :=
  box8291_12_gram20_run0_eq

private def box8291_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram20_run0 0 0 0 6 (148339018278257) false).map Grid.toRows)
private def box8291_12_gram20_left : Option (Grid 12) := box8291_12_gram20_leftRows.map Grid.ofRows
private theorem box8291_12_gram20_left_eq : splitChild? row8291Orientation.signs box8291_12_gram20_run0 0 0 0 6 (148339018278257) false = box8291_12_gram20_left := by decide +kernel

private def box8291_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram20_run0 0 0 0 6 (148339018278257) true).map Grid.toRows)
private def box8291_12_gram20_right : Option (Grid 12) := box8291_12_gram20_rightRows.map Grid.ofRows
private theorem box8291_12_gram20_right_eq : splitChild? row8291Orientation.signs box8291_12_gram20_run0 0 0 0 6 (148339018278257) true = box8291_12_gram20_right := by decide +kernel

private def box8291_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram20_left.bind (run row8291Orientation.signs 13 0x75b885b785a0754087a950a2504254a0a780874080a6a286a064))).map Grid.toRows)
private def box8291_12_gram21_run0 : Option (Grid 12) := box8291_12_gram21_run0Rows.map Grid.ofRows
private theorem box8291_12_gram21_run0_eq : (box8291_12_gram20_left.bind (run row8291Orientation.signs 13 0x75b885b785a0754087a950a2504254a0a780874080a6a286a064)) = box8291_12_gram21_run0 := by decide +kernel

private theorem box8291_12_gram21_run : box8291_12_gram20_left.bind (run row8291Orientation.signs 13 0x75b885b785a0754087a950a2504254a0a780874080a6a286a064) = box8291_12_gram21_run0 :=
  box8291_12_gram21_run0_eq

def box8291_12_gram21 : Tree 12 := .close 13 0x75b885b785a0754087a950a2504254a0a780874080a6a286a064
private theorem box8291_12_gram21_checked : box8291_12_gram21.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box8291_12_gram21_run (by decide +kernel)

private def box8291_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram20_right.bind (run row8291Orientation.signs 32 0x72b5b2a5b274725454a2ba80b480724075b885b780a6a28642a58264b0737043b052b342a042504285a0b480754082403240432087a9b097a286b2a542a582949084b964705454a250a2a7928062b052a0425042754082407240a28642a5829454a250a280628240a28642a58294a09490848062a28642a582948240a28642a580628240a2868062824080a6a0648062))).map Grid.toRows)
private def box8291_12_gram22_run0 : Option (Grid 12) := box8291_12_gram22_run0Rows.map Grid.ofRows
private theorem box8291_12_gram22_run0_eq : (box8291_12_gram20_right.bind (run row8291Orientation.signs 32 0x72b5b2a5b274725454a2ba80b480724075b885b780a6a28642a58264b0737043b052b342a042504285a0b480754082403240432087a9b097a286b2a542a582949084b964705454a250a2a7928062b052a0425042754082407240a28642a5829454a250a280628240a28642a58294a09490848062a28642a582948240a28642a580628240a2868062824080a6a0648062)) = box8291_12_gram22_run0 := by decide +kernel

private def box8291_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram22_run0.bind (run row8291Orientation.signs 32 0x72b5b2a5b274725454a2ba80b480724075b885b780a6a28642a58264b0737043b052b342a042504285a0b480754082403240432087a9b097a286b2a542a582949084b964705454a250a2a7928062b052))).map Grid.toRows)
private def box8291_12_gram22_run32 : Option (Grid 12) := box8291_12_gram22_run32Rows.map Grid.ofRows
private theorem box8291_12_gram22_run32_eq : (box8291_12_gram22_run0.bind (run row8291Orientation.signs 32 0x72b5b2a5b274725454a2ba80b480724075b885b780a6a28642a58264b0737043b052b342a042504285a0b480754082403240432087a9b097a286b2a542a582949084b964705454a250a2a7928062b052)) = box8291_12_gram22_run32 := by decide +kernel

private def box8291_12_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram22_run32.bind (run row8291Orientation.signs 8 0x72b5b2a5b274725454a2ba80b4807240))).map Grid.toRows)
private def box8291_12_gram22_run64 : Option (Grid 12) := box8291_12_gram22_run64Rows.map Grid.ofRows
private theorem box8291_12_gram22_run64_eq : (box8291_12_gram22_run32.bind (run row8291Orientation.signs 8 0x72b5b2a5b274725454a2ba80b4807240)) = box8291_12_gram22_run64 := by decide +kernel

private theorem box8291_12_gram22_run : box8291_12_gram20_right.bind (run row8291Orientation.signs 72 0x72b5b2a5b274725454a2ba80b480724075b885b780a6a28642a58264b0737043b052b342a042504285a0b480754082403240432087a9b097a286b2a542a582949084b964705454a250a2a7928062b052a0425042754082407240a28642a5829454a250a280628240a28642a58294a09490848062a28642a582948240a28642a580628240a2868062824080a6a0648062) = box8291_12_gram22_run64 :=
  run_from_eq row8291Orientation.signs 32 40 0x72b5b2a5b274725454a2ba80b480724075b885b780a6a28642a58264b0737043b052b342a042504285a0b480754082403240432087a9b097a286b2a542a582949084b964705454a250a2a7928062b052a0425042754082407240a28642a5829454a250a280628240a28642a58294a09490848062a28642a582948240a28642a580628240a2868062824080a6a0648062 box8291_12_gram22_run0_eq (run_from_eq row8291Orientation.signs 32 8 0x72b5b2a5b274725454a2ba80b480724075b885b780a6a28642a58264b0737043b052b342a042504285a0b480754082403240432087a9b097a286b2a542a582949084b964705454a250a2a7928062b052 box8291_12_gram22_run32_eq (box8291_12_gram22_run64_eq))

def box8291_12_gram22 : Tree 12 := .close 72 0x72b5b2a5b274725454a2ba80b480724075b885b780a6a28642a58264b0737043b052b342a042504285a0b480754082403240432087a9b097a286b2a542a582949084b964705454a250a2a7928062b052a0425042754082407240a28642a5829454a250a280628240a28642a58294a09490848062a28642a582948240a28642a580628240a2868062824080a6a0648062
private theorem box8291_12_gram22_checked : box8291_12_gram22.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box8291_12_gram22_run (by decide +kernel)

def box8291_12_gram20 : Tree 12 := .split 9 0x82408062824072307043a041804132404310 0 6 (148339018278257) box8291_12_gram21 box8291_12_gram22
private theorem box8291_12_gram20_checked : box8291_12_gram20.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box8291_12_gram20_run box8291_12_gram20_left_eq box8291_12_gram20_right_eq box8291_12_gram21_checked box8291_12_gram22_checked

private def box8291_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram19_right.bind (run row8291Orientation.signs 32 0x51305320512050a8a09885b753b7b38780a5a085a094507454a280625062b3429042b4807540834082403240214087a965a885b7b097b987a286928642a582945074b24354a250a2a7928062b052b3429042754082407240324087a9b487b387a286928642a5a09490845074b24354a250a2a7928062b34275408340824087a9a286a0949084507454a2a79280628240a286806282407240723080a6a0647043806282919261324021404310))).map Grid.toRows)
private def box8291_12_gram23_run0 : Option (Grid 12) := box8291_12_gram23_run0Rows.map Grid.ofRows
private theorem box8291_12_gram23_run0_eq : (box8291_12_gram19_right.bind (run row8291Orientation.signs 32 0x51305320512050a8a09885b753b7b38780a5a085a094507454a280625062b3429042b4807540834082403240214087a965a885b7b097b987a286928642a582945074b24354a250a2a7928062b052b3429042754082407240324087a9b487b387a286928642a5a09490845074b24354a250a2a7928062b34275408340824087a9a286a0949084507454a2a79280628240a286806282407240723080a6a0647043806282919261324021404310)) = box8291_12_gram23_run0 := by decide +kernel

private def box8291_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram23_run0.bind (run row8291Orientation.signs 32 0x51305320512050a8a09885b753b7b38780a5a085a094507454a280625062b3429042b4807540834082403240214087a965a885b7b097b987a286928642a582945074b24354a250a2a7928062b052b3429042754082407240324087a9b487b387a286928642a5a09490845074))).map Grid.toRows)
private def box8291_12_gram23_run32 : Option (Grid 12) := box8291_12_gram23_run32Rows.map Grid.ofRows
private theorem box8291_12_gram23_run32_eq : (box8291_12_gram23_run0.bind (run row8291Orientation.signs 32 0x51305320512050a8a09885b753b7b38780a5a085a094507454a280625062b3429042b4807540834082403240214087a965a885b7b097b987a286928642a582945074b24354a250a2a7928062b052b3429042754082407240324087a9b487b387a286928642a5a09490845074)) = box8291_12_gram23_run32 := by decide +kernel

private def box8291_12_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram23_run32.bind (run row8291Orientation.signs 22 0x51305320512050a8a09885b753b7b38780a5a085a094507454a280625062b3429042b4807540834082403240))).map Grid.toRows)
private def box8291_12_gram23_run64 : Option (Grid 12) := box8291_12_gram23_run64Rows.map Grid.ofRows
private theorem box8291_12_gram23_run64_eq : (box8291_12_gram23_run32.bind (run row8291Orientation.signs 22 0x51305320512050a8a09885b753b7b38780a5a085a094507454a280625062b3429042b4807540834082403240)) = box8291_12_gram23_run64 := by decide +kernel

private theorem box8291_12_gram23_run : box8291_12_gram19_right.bind (run row8291Orientation.signs 86 0x51305320512050a8a09885b753b7b38780a5a085a094507454a280625062b3429042b4807540834082403240214087a965a885b7b097b987a286928642a582945074b24354a250a2a7928062b052b3429042754082407240324087a9b487b387a286928642a5a09490845074b24354a250a2a7928062b34275408340824087a9a286a0949084507454a2a79280628240a286806282407240723080a6a0647043806282919261324021404310) = box8291_12_gram23_run64 :=
  run_from_eq row8291Orientation.signs 32 54 0x51305320512050a8a09885b753b7b38780a5a085a094507454a280625062b3429042b4807540834082403240214087a965a885b7b097b987a286928642a582945074b24354a250a2a7928062b052b3429042754082407240324087a9b487b387a286928642a5a09490845074b24354a250a2a7928062b34275408340824087a9a286a0949084507454a2a79280628240a286806282407240723080a6a0647043806282919261324021404310 box8291_12_gram23_run0_eq (run_from_eq row8291Orientation.signs 32 22 0x51305320512050a8a09885b753b7b38780a5a085a094507454a280625062b3429042b4807540834082403240214087a965a885b7b097b987a286928642a582945074b24354a250a2a7928062b052b3429042754082407240324087a9b487b387a286928642a5a09490845074 box8291_12_gram23_run32_eq (box8291_12_gram23_run64_eq))

def box8291_12_gram23 : Tree 12 := .close 86 0x51305320512050a8a09885b753b7b38780a5a085a094507454a280625062b3429042b4807540834082403240214087a965a885b7b097b987a286928642a582945074b24354a250a2a7928062b052b3429042754082407240324087a9b487b387a286928642a5a09490845074b24354a250a2a7928062b34275408340824087a9a286a0949084507454a2a79280628240a286806282407240723080a6a0647043806282919261324021404310
private theorem box8291_12_gram23_checked : box8291_12_gram23.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box8291_12_gram23_run (by decide +kernel)

def box8291_12_gram19 : Tree 12 := .split 3 0x80a6a0645062 0 4 (39345787009396) box8291_12_gram20 box8291_12_gram23
private theorem box8291_12_gram19_checked : box8291_12_gram19.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box8291_12_gram19_run box8291_12_gram19_left_eq box8291_12_gram19_right_eq box8291_12_gram20_checked box8291_12_gram23_checked

def box8291_12_gram15 : Tree 12 := .split 2 0x70319041 0 6 (137270758569730) box8291_12_gram16 box8291_12_gram19
private theorem box8291_12_gram15_checked : box8291_12_gram15.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box8291_12_gram15_run box8291_12_gram15_left_eq box8291_12_gram15_right_eq box8291_12_gram16_checked box8291_12_gram19_checked

private def box8291_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram14_right.bind (run row8291Orientation.signs 11 0x72305320908490647043806282919261804121404310))).map Grid.toRows)
private def box8291_12_gram24_run0 : Option (Grid 12) := box8291_12_gram24_run0Rows.map Grid.ofRows
private theorem box8291_12_gram24_run0_eq : (box8291_12_gram14_right.bind (run row8291Orientation.signs 11 0x72305320908490647043806282919261804121404310)) = box8291_12_gram24_run0 := by decide +kernel

private theorem box8291_12_gram24_run : box8291_12_gram14_right.bind (run row8291Orientation.signs 11 0x72305320908490647043806282919261804121404310) = box8291_12_gram24_run0 :=
  box8291_12_gram24_run0_eq

private def box8291_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram24_run0 0 0 0 6 (137270758569730) false).map Grid.toRows)
private def box8291_12_gram24_left : Option (Grid 12) := box8291_12_gram24_leftRows.map Grid.ofRows
private theorem box8291_12_gram24_left_eq : splitChild? row8291Orientation.signs box8291_12_gram24_run0 0 0 0 6 (137270758569730) false = box8291_12_gram24_left := by decide +kernel

private def box8291_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram24_run0 0 0 0 6 (137270758569730) true).map Grid.toRows)
private def box8291_12_gram24_right : Option (Grid 12) := box8291_12_gram24_rightRows.map Grid.ofRows
private theorem box8291_12_gram24_right_eq : splitChild? row8291Orientation.signs box8291_12_gram24_run0 0 0 0 6 (137270758569730) true = box8291_12_gram24_right := by decide +kernel

private def box8291_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram24_left.bind (run row8291Orientation.signs 8 0x42a5a28682969261214042a5a2868296))).map Grid.toRows)
private def box8291_12_gram25_run0 : Option (Grid 12) := box8291_12_gram25_run0Rows.map Grid.ofRows
private theorem box8291_12_gram25_run0_eq : (box8291_12_gram24_left.bind (run row8291Orientation.signs 8 0x42a5a28682969261214042a5a2868296)) = box8291_12_gram25_run0 := by decide +kernel

private theorem box8291_12_gram25_run : box8291_12_gram24_left.bind (run row8291Orientation.signs 8 0x42a5a28682969261214042a5a2868296) = box8291_12_gram25_run0 :=
  box8291_12_gram25_run0_eq

private def box8291_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram25_run0 0 0 0 4 (64861038059274) false).map Grid.toRows)
private def box8291_12_gram25_left : Option (Grid 12) := box8291_12_gram25_leftRows.map Grid.ofRows
private theorem box8291_12_gram25_left_eq : splitChild? row8291Orientation.signs box8291_12_gram25_run0 0 0 0 4 (64861038059274) false = box8291_12_gram25_left := by decide +kernel

private def box8291_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram25_run0 0 0 0 4 (64861038059274) true).map Grid.toRows)
private def box8291_12_gram25_right : Option (Grid 12) := box8291_12_gram25_rightRows.map Grid.ofRows
private theorem box8291_12_gram25_right_eq : splitChild? row8291Orientation.signs box8291_12_gram25_run0 0 0 0 4 (64861038059274) true = box8291_12_gram25_right := by decide +kernel

private def box8291_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram25_left.bind (run row8291Orientation.signs 32 0x80a58095a085a09490545062a05295a865a885b7a28695a48294507454a292617540214087a942a5507454a250a2a7927240a2868294a094704390429261804121404310))).map Grid.toRows)
private def box8291_12_gram26_run0 : Option (Grid 12) := box8291_12_gram26_run0Rows.map Grid.ofRows
private theorem box8291_12_gram26_run0_eq : (box8291_12_gram25_left.bind (run row8291Orientation.signs 32 0x80a58095a085a09490545062a05295a865a885b7a28695a48294507454a292617540214087a942a5507454a250a2a7927240a2868294a094704390429261804121404310)) = box8291_12_gram26_run0 := by decide +kernel

private def box8291_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram26_run0.bind (run row8291Orientation.signs 2 0x80a58095))).map Grid.toRows)
private def box8291_12_gram26_run32 : Option (Grid 12) := box8291_12_gram26_run32Rows.map Grid.ofRows
private theorem box8291_12_gram26_run32_eq : (box8291_12_gram26_run0.bind (run row8291Orientation.signs 2 0x80a58095)) = box8291_12_gram26_run32 := by decide +kernel

private theorem box8291_12_gram26_run : box8291_12_gram25_left.bind (run row8291Orientation.signs 34 0x80a58095a085a09490545062a05295a865a885b7a28695a48294507454a292617540214087a942a5507454a250a2a7927240a2868294a094704390429261804121404310) = box8291_12_gram26_run32 :=
  run_from_eq row8291Orientation.signs 32 2 0x80a58095a085a09490545062a05295a865a885b7a28695a48294507454a292617540214087a942a5507454a250a2a7927240a2868294a094704390429261804121404310 box8291_12_gram26_run0_eq (box8291_12_gram26_run32_eq)

def box8291_12_gram26 : Tree 12 := .close 34 0x80a58095a085a09490545062a05295a865a885b7a28695a48294507454a292617540214087a942a5507454a250a2a7927240a2868294a094704390429261804121404310
private theorem box8291_12_gram26_checked : box8291_12_gram26.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box8291_12_gram26_run (by decide +kernel)

private def box8291_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram25_right.bind (run row8291Orientation.signs 32 0x705454a37543704353a2549250925062a352a3429042543292613240214074b895a865a885b742a55374754354a253a2a340324087a953b7b387a28642a595a48294a094a7929042754083405340724087a9a28642a5507454a250a2a7928296a2868294a0947243704390429261a341a0418041324021404310))).map Grid.toRows)
private def box8291_12_gram27_run0 : Option (Grid 12) := box8291_12_gram27_run0Rows.map Grid.ofRows
private theorem box8291_12_gram27_run0_eq : (box8291_12_gram25_right.bind (run row8291Orientation.signs 32 0x705454a37543704353a2549250925062a352a3429042543292613240214074b895a865a885b742a55374754354a253a2a340324087a953b7b387a28642a595a48294a094a7929042754083405340724087a9a28642a5507454a250a2a7928296a2868294a0947243704390429261a341a0418041324021404310)) = box8291_12_gram27_run0 := by decide +kernel

private def box8291_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram27_run0.bind (run row8291Orientation.signs 29 0x705454a37543704353a2549250925062a352a3429042543292613240214074b895a865a885b742a55374754354a253a2a340324087a953b7b387))).map Grid.toRows)
private def box8291_12_gram27_run32 : Option (Grid 12) := box8291_12_gram27_run32Rows.map Grid.ofRows
private theorem box8291_12_gram27_run32_eq : (box8291_12_gram27_run0.bind (run row8291Orientation.signs 29 0x705454a37543704353a2549250925062a352a3429042543292613240214074b895a865a885b742a55374754354a253a2a340324087a953b7b387)) = box8291_12_gram27_run32 := by decide +kernel

private theorem box8291_12_gram27_run : box8291_12_gram25_right.bind (run row8291Orientation.signs 61 0x705454a37543704353a2549250925062a352a3429042543292613240214074b895a865a885b742a55374754354a253a2a340324087a953b7b387a28642a595a48294a094a7929042754083405340724087a9a28642a5507454a250a2a7928296a2868294a0947243704390429261a341a0418041324021404310) = box8291_12_gram27_run32 :=
  run_from_eq row8291Orientation.signs 32 29 0x705454a37543704353a2549250925062a352a3429042543292613240214074b895a865a885b742a55374754354a253a2a340324087a953b7b387a28642a595a48294a094a7929042754083405340724087a9a28642a5507454a250a2a7928296a2868294a0947243704390429261a341a0418041324021404310 box8291_12_gram27_run0_eq (box8291_12_gram27_run32_eq)

def box8291_12_gram27 : Tree 12 := .close 61 0x705454a37543704353a2549250925062a352a3429042543292613240214074b895a865a885b742a55374754354a253a2a340324087a953b7b387a28642a595a48294a094a7929042754083405340724087a9a28642a5507454a250a2a7928296a2868294a0947243704390429261a341a0418041324021404310
private theorem box8291_12_gram27_checked : box8291_12_gram27.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box8291_12_gram27_run (by decide +kernel)

def box8291_12_gram25 : Tree 12 := .split 8 0x42a5a28682969261214042a5a2868296 0 4 (64861038059274) box8291_12_gram26 box8291_12_gram27
private theorem box8291_12_gram25_checked : box8291_12_gram25.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box8291_12_gram25_run box8291_12_gram25_left_eq box8291_12_gram25_right_eq box8291_12_gram26_checked box8291_12_gram27_checked

private def box8291_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram24_right.bind (run row8291Orientation.signs 32 0x50a885b7a086507454a2806250628290754087a965a885b7a286928642a58294507454a250a2a79285a07540724087a9a28642a58294507454a250a2a28642a58290a780a2869286a08690848062829080a690a4a06490628062))).map Grid.toRows)
private def box8291_12_gram28_run0 : Option (Grid 12) := box8291_12_gram28_run0Rows.map Grid.ofRows
private theorem box8291_12_gram28_run0_eq : (box8291_12_gram24_right.bind (run row8291Orientation.signs 32 0x50a885b7a086507454a2806250628290754087a965a885b7a286928642a58294507454a250a2a79285a07540724087a9a28642a58294507454a250a2a28642a58290a780a2869286a08690848062829080a690a4a06490628062)) = box8291_12_gram28_run0 := by decide +kernel

private def box8291_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram28_run0.bind (run row8291Orientation.signs 13 0x50a885b7a086507454a2806250628290754087a965a885b7a286))).map Grid.toRows)
private def box8291_12_gram28_run32 : Option (Grid 12) := box8291_12_gram28_run32Rows.map Grid.ofRows
private theorem box8291_12_gram28_run32_eq : (box8291_12_gram28_run0.bind (run row8291Orientation.signs 13 0x50a885b7a086507454a2806250628290754087a965a885b7a286)) = box8291_12_gram28_run32 := by decide +kernel

private theorem box8291_12_gram28_run : box8291_12_gram24_right.bind (run row8291Orientation.signs 45 0x50a885b7a086507454a2806250628290754087a965a885b7a286928642a58294507454a250a2a79285a07540724087a9a28642a58294507454a250a2a28642a58290a780a2869286a08690848062829080a690a4a06490628062) = box8291_12_gram28_run32 :=
  run_from_eq row8291Orientation.signs 32 13 0x50a885b7a086507454a2806250628290754087a965a885b7a286928642a58294507454a250a2a79285a07540724087a9a28642a58294507454a250a2a28642a58290a780a2869286a08690848062829080a690a4a06490628062 box8291_12_gram28_run0_eq (box8291_12_gram28_run32_eq)

def box8291_12_gram28 : Tree 12 := .close 45 0x50a885b7a086507454a2806250628290754087a965a885b7a286928642a58294507454a250a2a79285a07540724087a9a28642a58294507454a250a2a28642a58290a780a2869286a08690848062829080a690a4a06490628062
private theorem box8291_12_gram28_checked : box8291_12_gram28.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box8291_12_gram28_run (by decide +kernel)

def box8291_12_gram24 : Tree 12 := .split 11 0x72305320908490647043806282919261804121404310 0 6 (137270758569730) box8291_12_gram25 box8291_12_gram28
private theorem box8291_12_gram24_checked : box8291_12_gram24.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box8291_12_gram24_run box8291_12_gram24_left_eq box8291_12_gram24_right_eq box8291_12_gram25_checked box8291_12_gram28_checked

def box8291_12_gram14 : Tree 12 := .split 0 0x0 0 4 (52103412534335) box8291_12_gram15 box8291_12_gram24
private theorem box8291_12_gram14_checked : box8291_12_gram14.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box8291_12_gram14_run box8291_12_gram14_left_eq box8291_12_gram14_right_eq box8291_12_gram15_checked box8291_12_gram24_checked

private def box8291_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram13_right.bind (run row8291Orientation.signs 31 0x20644062428642a5a2868294829042a5809490626042a286928642a58290a2869286809490628290928690846084829080a680949084a064806490624061))).map Grid.toRows)
private def box8291_12_gram29_run0 : Option (Grid 12) := box8291_12_gram29_run0Rows.map Grid.ofRows
private theorem box8291_12_gram29_run0_eq : (box8291_12_gram13_right.bind (run row8291Orientation.signs 31 0x20644062428642a5a2868294829042a5809490626042a286928642a58290a2869286809490628290928690846084829080a680949084a064806490624061)) = box8291_12_gram29_run0 := by decide +kernel

private theorem box8291_12_gram29_run : box8291_12_gram13_right.bind (run row8291Orientation.signs 31 0x20644062428642a5a2868294829042a5809490626042a286928642a58290a2869286809490628290928690846084829080a680949084a064806490624061) = box8291_12_gram29_run0 :=
  box8291_12_gram29_run0_eq

def box8291_12_gram29 : Tree 12 := .close 31 0x20644062428642a5a2868294829042a5809490626042a286928642a58290a2869286809490628290928690846084829080a680949084a064806490624061
private theorem box8291_12_gram29_checked : box8291_12_gram29.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box8291_12_gram29_run (by decide +kernel)

def box8291_12_gram13 : Tree 12 := .split 0 0x0 0 6 (159407277986785) box8291_12_gram14 box8291_12_gram29
private theorem box8291_12_gram13_checked : box8291_12_gram13.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box8291_12_gram13_run box8291_12_gram13_left_eq box8291_12_gram13_right_eq box8291_12_gram14_checked box8291_12_gram29_checked

private def box8291_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram12_right.bind (run row8291Orientation.signs 2 0xa0649062))).map Grid.toRows)
private def box8291_12_gram30_run0 : Option (Grid 12) := box8291_12_gram30_run0Rows.map Grid.ofRows
private theorem box8291_12_gram30_run0_eq : (box8291_12_gram12_right.bind (run row8291Orientation.signs 2 0xa0649062)) = box8291_12_gram30_run0 := by decide +kernel

private theorem box8291_12_gram30_run : box8291_12_gram12_right.bind (run row8291Orientation.signs 2 0xa0649062) = box8291_12_gram30_run0 :=
  box8291_12_gram30_run0_eq

private def box8291_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram30_run0 0 0 0 6 (140021963408856) false).map Grid.toRows)
private def box8291_12_gram30_left : Option (Grid 12) := box8291_12_gram30_leftRows.map Grid.ofRows
private theorem box8291_12_gram30_left_eq : splitChild? row8291Orientation.signs box8291_12_gram30_run0 0 0 0 6 (140021963408856) false = box8291_12_gram30_left := by decide +kernel

private def box8291_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram30_run0 0 0 0 6 (140021963408856) true).map Grid.toRows)
private def box8291_12_gram30_right : Option (Grid 12) := box8291_12_gram30_rightRows.map Grid.ofRows
private theorem box8291_12_gram30_right_eq : splitChild? row8291Orientation.signs box8291_12_gram30_run0 0 0 0 6 (140021963408856) true = box8291_12_gram30_right := by decide +kernel

private theorem box8291_12_gram31_run : box8291_12_gram30_left.bind (run row8291Orientation.signs 0 0x0) = box8291_12_gram30_left :=
  run_from_zero row8291Orientation.signs 0 box8291_12_gram30_left

private def box8291_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram30_left 0 0 0 4 (96075672150138) false).map Grid.toRows)
private def box8291_12_gram31_left : Option (Grid 12) := box8291_12_gram31_leftRows.map Grid.ofRows
private theorem box8291_12_gram31_left_eq : splitChild? row8291Orientation.signs box8291_12_gram30_left 0 0 0 4 (96075672150138) false = box8291_12_gram31_left := by decide +kernel

private def box8291_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram30_left 0 0 0 4 (96075672150138) true).map Grid.toRows)
private def box8291_12_gram31_right : Option (Grid 12) := box8291_12_gram31_rightRows.map Grid.ofRows
private theorem box8291_12_gram31_right_eq : splitChild? row8291Orientation.signs box8291_12_gram30_left 0 0 0 4 (96075672150138) true = box8291_12_gram31_right := by decide +kernel

private def box8291_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram31_left.bind (run row8291Orientation.signs 32 0x82b772b5b2a58294b2437243b3428790ba80b48075403240b087a286a08672b542a58294b0738062b052a28642a582945074b24354a250a275403240b487b387a286a08642a5507454a280628790834083a68296a28682949084a36470438062829192618041634021404310))).map Grid.toRows)
private def box8291_12_gram32_run0 : Option (Grid 12) := box8291_12_gram32_run0Rows.map Grid.ofRows
private theorem box8291_12_gram32_run0_eq : (box8291_12_gram31_left.bind (run row8291Orientation.signs 32 0x82b772b5b2a58294b2437243b3428790ba80b48075403240b087a286a08672b542a58294b0738062b052a28642a582945074b24354a250a275403240b487b387a286a08642a5507454a280628790834083a68296a28682949084a36470438062829192618041634021404310)) = box8291_12_gram32_run0 := by decide +kernel

private def box8291_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram32_run0.bind (run row8291Orientation.signs 22 0x82b772b5b2a58294b2437243b3428790ba80b48075403240b087a286a08672b542a58294b0738062b052a286))).map Grid.toRows)
private def box8291_12_gram32_run32 : Option (Grid 12) := box8291_12_gram32_run32Rows.map Grid.ofRows
private theorem box8291_12_gram32_run32_eq : (box8291_12_gram32_run0.bind (run row8291Orientation.signs 22 0x82b772b5b2a58294b2437243b3428790ba80b48075403240b087a286a08672b542a58294b0738062b052a286)) = box8291_12_gram32_run32 := by decide +kernel

private theorem box8291_12_gram32_run : box8291_12_gram31_left.bind (run row8291Orientation.signs 54 0x82b772b5b2a58294b2437243b3428790ba80b48075403240b087a286a08672b542a58294b0738062b052a28642a582945074b24354a250a275403240b487b387a286a08642a5507454a280628790834083a68296a28682949084a36470438062829192618041634021404310) = box8291_12_gram32_run32 :=
  run_from_eq row8291Orientation.signs 32 22 0x82b772b5b2a58294b2437243b3428790ba80b48075403240b087a286a08672b542a58294b0738062b052a28642a582945074b24354a250a275403240b487b387a286a08642a5507454a280628790834083a68296a28682949084a36470438062829192618041634021404310 box8291_12_gram32_run0_eq (box8291_12_gram32_run32_eq)

def box8291_12_gram32 : Tree 12 := .close 54 0x82b772b5b2a58294b2437243b3428790ba80b48075403240b087a286a08672b542a58294b0738062b052a28642a582945074b24354a250a275403240b487b387a286a08642a5507454a280628790834083a68296a28682949084a36470438062829192618041634021404310
private theorem box8291_12_gram32_checked : box8291_12_gram32.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box8291_12_gram32_run (by decide +kernel)

private def box8291_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram31_right.bind (run row8291Orientation.signs 1 0x6140))).map Grid.toRows)
private def box8291_12_gram33_run0 : Option (Grid 12) := box8291_12_gram33_run0Rows.map Grid.ofRows
private theorem box8291_12_gram33_run0_eq : (box8291_12_gram31_right.bind (run row8291Orientation.signs 1 0x6140)) = box8291_12_gram33_run0 := by decide +kernel

private theorem box8291_12_gram33_run : box8291_12_gram31_right.bind (run row8291Orientation.signs 1 0x6140) = box8291_12_gram33_run0 :=
  box8291_12_gram33_run0_eq

def box8291_12_gram33 : Tree 12 := .close 1 0x6140
private theorem box8291_12_gram33_checked : box8291_12_gram33.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box8291_12_gram33_run (by decide +kernel)

def box8291_12_gram31 : Tree 12 := .split 0 0x0 0 4 (96075672150138) box8291_12_gram32 box8291_12_gram33
private theorem box8291_12_gram31_checked : box8291_12_gram31.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box8291_12_gram31_run box8291_12_gram31_left_eq box8291_12_gram31_right_eq box8291_12_gram32_checked box8291_12_gram33_checked

private def box8291_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram30_right.bind (run row8291Orientation.signs 1 0x6140))).map Grid.toRows)
private def box8291_12_gram34_run0 : Option (Grid 12) := box8291_12_gram34_run0Rows.map Grid.ofRows
private theorem box8291_12_gram34_run0_eq : (box8291_12_gram30_right.bind (run row8291Orientation.signs 1 0x6140)) = box8291_12_gram34_run0 := by decide +kernel

private theorem box8291_12_gram34_run : box8291_12_gram30_right.bind (run row8291Orientation.signs 1 0x6140) = box8291_12_gram34_run0 :=
  box8291_12_gram34_run0_eq

def box8291_12_gram34 : Tree 12 := .close 1 0x6140
private theorem box8291_12_gram34_checked : box8291_12_gram34.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box8291_12_gram34_run (by decide +kernel)

def box8291_12_gram30 : Tree 12 := .split 2 0xa0649062 0 6 (140021963408856) box8291_12_gram31 box8291_12_gram34
private theorem box8291_12_gram30_checked : box8291_12_gram30.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box8291_12_gram30_run box8291_12_gram30_left_eq box8291_12_gram30_right_eq box8291_12_gram31_checked box8291_12_gram34_checked

def box8291_12_gram12 : Tree 12 := .split 1 0x5062 0 4 (77618663584213) box8291_12_gram13 box8291_12_gram30
theorem box8291_12_gram12_checked : box8291_12_gram12.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box8291_12_gram12_run box8291_12_gram12_left_eq box8291_12_gram12_right_eq box8291_12_gram13_checked box8291_12_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
