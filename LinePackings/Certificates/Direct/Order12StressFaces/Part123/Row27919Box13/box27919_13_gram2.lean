module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.Bounds

/-! # Gram checks for row 27919 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram1_left.bind (run row27919Orientation.signs 15 0x73214350321021b5b17576b25471b7515021b28771b5b17585b2b7818271))).map Grid.toRows)
private def box27919_13_gram2_run0 : Option (Grid 12) := box27919_13_gram2_run0Rows.map Grid.ofRows
private theorem box27919_13_gram2_run0_eq : (box27919_13_gram1_left.bind (run row27919Orientation.signs 15 0x73214350321021b5b17576b25471b7515021b28771b5b17585b2b7818271)) = box27919_13_gram2_run0 := by decide +kernel

private theorem box27919_13_gram2_run : box27919_13_gram1_left.bind (run row27919Orientation.signs 15 0x73214350321021b5b17576b25471b7515021b28771b5b17585b2b7818271) = box27919_13_gram2_run0 :=
  box27919_13_gram2_run0_eq

private def box27919_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram2_run0 0 0 3 7 (63233413803509) false).map Grid.toRows)
private def box27919_13_gram2_left : Option (Grid 12) := box27919_13_gram2_leftRows.map Grid.ofRows
private theorem box27919_13_gram2_left_eq : splitChild? row27919Orientation.signs box27919_13_gram2_run0 0 0 3 7 (63233413803509) false = box27919_13_gram2_left := by decide +kernel

private def box27919_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram2_run0 0 0 3 7 (63233413803509) true).map Grid.toRows)
private def box27919_13_gram2_right : Option (Grid 12) := box27919_13_gram2_rightRows.map Grid.ofRows
private theorem box27919_13_gram2_right_eq : splitChild? row27919Orientation.signs box27919_13_gram2_run0 0 0 3 7 (63233413803509) true = box27919_13_gram2_right := by decide +kernel

private theorem box27919_13_gram3_run : box27919_13_gram2_left.bind (run row27919Orientation.signs 0 0x0) = box27919_13_gram2_left :=
  run_from_zero row27919Orientation.signs 0 box27919_13_gram2_left

private def box27919_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram2_left 0 0 3 7 (45470699021474) false).map Grid.toRows)
private def box27919_13_gram3_left : Option (Grid 12) := box27919_13_gram3_leftRows.map Grid.ofRows
private theorem box27919_13_gram3_left_eq : splitChild? row27919Orientation.signs box27919_13_gram2_left 0 0 3 7 (45470699021474) false = box27919_13_gram3_left := by decide +kernel

private def box27919_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram2_left 0 0 3 7 (45470699021474) true).map Grid.toRows)
private def box27919_13_gram3_right : Option (Grid 12) := box27919_13_gram3_rightRows.map Grid.ofRows
private theorem box27919_13_gram3_right_eq : splitChild? row27919Orientation.signs box27919_13_gram2_left 0 0 3 7 (45470699021474) true = box27919_13_gram3_right := by decide +kernel

private def box27919_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram3_left.bind (run row27919Orientation.signs 7 0x96b565b2528782b597b852878573))).map Grid.toRows)
private def box27919_13_gram4_run0 : Option (Grid 12) := box27919_13_gram4_run0Rows.map Grid.ofRows
private theorem box27919_13_gram4_run0_eq : (box27919_13_gram3_left.bind (run row27919Orientation.signs 7 0x96b565b2528782b597b852878573)) = box27919_13_gram4_run0 := by decide +kernel

private theorem box27919_13_gram4_run : box27919_13_gram3_left.bind (run row27919Orientation.signs 7 0x96b565b2528782b597b852878573) = box27919_13_gram4_run0 :=
  box27919_13_gram4_run0_eq

private def box27919_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram4_run0 0 0 1 7 (-129982043657727) false).map Grid.toRows)
private def box27919_13_gram4_left : Option (Grid 12) := box27919_13_gram4_leftRows.map Grid.ofRows
private theorem box27919_13_gram4_left_eq : splitChild? row27919Orientation.signs box27919_13_gram4_run0 0 0 1 7 (-129982043657727) false = box27919_13_gram4_left := by decide +kernel

private def box27919_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram4_run0 0 0 1 7 (-129982043657727) true).map Grid.toRows)
private def box27919_13_gram4_right : Option (Grid 12) := box27919_13_gram4_rightRows.map Grid.ofRows
private theorem box27919_13_gram4_right_eq : splitChild? row27919Orientation.signs box27919_13_gram4_run0 0 0 1 7 (-129982043657727) true = box27919_13_gram4_right := by decide +kernel

private def box27919_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram4_left.bind (run row27919Orientation.signs 2 0x87b28271))).map Grid.toRows)
private def box27919_13_gram5_run0 : Option (Grid 12) := box27919_13_gram5_run0Rows.map Grid.ofRows
private theorem box27919_13_gram5_run0_eq : (box27919_13_gram4_left.bind (run row27919Orientation.signs 2 0x87b28271)) = box27919_13_gram5_run0 := by decide +kernel

private theorem box27919_13_gram5_run : box27919_13_gram4_left.bind (run row27919Orientation.signs 2 0x87b28271) = box27919_13_gram5_run0 :=
  box27919_13_gram5_run0_eq

def box27919_13_gram5 : Tree 12 := .close 2 0x87b28271
private theorem box27919_13_gram5_checked : box27919_13_gram5.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram5_run (by decide +kernel)

private def box27919_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram4_right.bind (run row27919Orientation.signs 23 0x768363b9967363b973b843b89673975363b9638792b6b37576b2b35232715341b287528782b5b47554714371b751))).map Grid.toRows)
private def box27919_13_gram6_run0 : Option (Grid 12) := box27919_13_gram6_run0Rows.map Grid.ofRows
private theorem box27919_13_gram6_run0_eq : (box27919_13_gram4_right.bind (run row27919Orientation.signs 23 0x768363b9967363b973b843b89673975363b9638792b6b37576b2b35232715341b287528782b5b47554714371b751)) = box27919_13_gram6_run0 := by decide +kernel

private theorem box27919_13_gram6_run : box27919_13_gram4_right.bind (run row27919Orientation.signs 23 0x768363b9967363b973b843b89673975363b9638792b6b37576b2b35232715341b287528782b5b47554714371b751) = box27919_13_gram6_run0 :=
  box27919_13_gram6_run0_eq

private def box27919_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram6_run0 0 0 3 7 (36814302758410) false).map Grid.toRows)
private def box27919_13_gram6_left : Option (Grid 12) := box27919_13_gram6_leftRows.map Grid.ofRows
private theorem box27919_13_gram6_left_eq : splitChild? row27919Orientation.signs box27919_13_gram6_run0 0 0 3 7 (36814302758410) false = box27919_13_gram6_left := by decide +kernel

private def box27919_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram6_run0 0 0 3 7 (36814302758410) true).map Grid.toRows)
private def box27919_13_gram6_right : Option (Grid 12) := box27919_13_gram6_rightRows.map Grid.ofRows
private theorem box27919_13_gram6_right_eq : splitChild? row27919Orientation.signs box27919_13_gram6_run0 0 0 3 7 (36814302758410) true = box27919_13_gram6_right := by decide +kernel

private def box27919_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram6_left.bind (run row27919Orientation.signs 32 0x96a4967397537653645395b294b0b490974063b964a943b8638794a66485b0847683967385736573907397537653925365b2b352b0525341403163b964a9b38763875287328782b5768396738573807350739753945343717031))).map Grid.toRows)
private def box27919_13_gram7_run0 : Option (Grid 12) := box27919_13_gram7_run0Rows.map Grid.ofRows
private theorem box27919_13_gram7_run0_eq : (box27919_13_gram6_left.bind (run row27919Orientation.signs 32 0x96a4967397537653645395b294b0b490974063b964a943b8638794a66485b0847683967385736573907397537653925365b2b352b0525341403163b964a9b38763875287328782b5768396738573807350739753945343717031)) = box27919_13_gram7_run0 := by decide +kernel

private def box27919_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram7_run0.bind (run row27919Orientation.signs 13 0x96a4967397537653645395b294b0b490974063b964a943b86387))).map Grid.toRows)
private def box27919_13_gram7_run32 : Option (Grid 12) := box27919_13_gram7_run32Rows.map Grid.ofRows
private theorem box27919_13_gram7_run32_eq : (box27919_13_gram7_run0.bind (run row27919Orientation.signs 13 0x96a4967397537653645395b294b0b490974063b964a943b86387)) = box27919_13_gram7_run32 := by decide +kernel

private theorem box27919_13_gram7_run : box27919_13_gram6_left.bind (run row27919Orientation.signs 45 0x96a4967397537653645395b294b0b490974063b964a943b8638794a66485b0847683967385736573907397537653925365b2b352b0525341403163b964a9b38763875287328782b5768396738573807350739753945343717031) = box27919_13_gram7_run32 :=
  run_from_eq row27919Orientation.signs 32 13 0x96a4967397537653645395b294b0b490974063b964a943b8638794a66485b0847683967385736573907397537653925365b2b352b0525341403163b964a9b38763875287328782b5768396738573807350739753945343717031 box27919_13_gram7_run0_eq (box27919_13_gram7_run32_eq)

def box27919_13_gram7 : Tree 12 := .close 45 0x96a4967397537653645395b294b0b490974063b964a943b8638794a66485b0847683967385736573907397537653925365b2b352b0525341403163b964a9b38763875287328782b5768396738573807350739753945343717031
private theorem box27919_13_gram7_checked : box27919_13_gram7.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram7_run (by decide +kernel)

private def box27919_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram6_right.bind (run row27919Orientation.signs 32 0x2130a3b964a9a194967397539453925395b26352ba42763232109253425165b22130321063b9528782b5b352b4812130528782b58175967385739173975343713271))).map Grid.toRows)
private def box27919_13_gram8_run0 : Option (Grid 12) := box27919_13_gram8_run0Rows.map Grid.ofRows
private theorem box27919_13_gram8_run0_eq : (box27919_13_gram6_right.bind (run row27919Orientation.signs 32 0x2130a3b964a9a194967397539453925395b26352ba42763232109253425165b22130321063b9528782b5b352b4812130528782b58175967385739173975343713271)) = box27919_13_gram8_run0 := by decide +kernel

private def box27919_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram8_run0.bind (run row27919Orientation.signs 1 0x2130))).map Grid.toRows)
private def box27919_13_gram8_run32 : Option (Grid 12) := box27919_13_gram8_run32Rows.map Grid.ofRows
private theorem box27919_13_gram8_run32_eq : (box27919_13_gram8_run0.bind (run row27919Orientation.signs 1 0x2130)) = box27919_13_gram8_run32 := by decide +kernel

private theorem box27919_13_gram8_run : box27919_13_gram6_right.bind (run row27919Orientation.signs 33 0x2130a3b964a9a194967397539453925395b26352ba42763232109253425165b22130321063b9528782b5b352b4812130528782b58175967385739173975343713271) = box27919_13_gram8_run32 :=
  run_from_eq row27919Orientation.signs 32 1 0x2130a3b964a9a194967397539453925395b26352ba42763232109253425165b22130321063b9528782b5b352b4812130528782b58175967385739173975343713271 box27919_13_gram8_run0_eq (box27919_13_gram8_run32_eq)

private def box27919_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram8_run32 0 0 1 7 (-122596113657539) false).map Grid.toRows)
private def box27919_13_gram8_left : Option (Grid 12) := box27919_13_gram8_leftRows.map Grid.ofRows
private theorem box27919_13_gram8_left_eq : splitChild? row27919Orientation.signs box27919_13_gram8_run32 0 0 1 7 (-122596113657539) false = box27919_13_gram8_left := by decide +kernel

private def box27919_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram8_run32 0 0 1 7 (-122596113657539) true).map Grid.toRows)
private def box27919_13_gram8_right : Option (Grid 12) := box27919_13_gram8_rightRows.map Grid.ofRows
private theorem box27919_13_gram8_right_eq : splitChild? row27919Orientation.signs box27919_13_gram8_run32 0 0 1 7 (-122596113657539) true = box27919_13_gram8_right := by decide +kernel

private def box27919_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram8_left.bind (run row27919Orientation.signs 26 0x42a9429792b694a642a6a296a295648596a4967365739753945364539253a54395b285b265b27632b2815471437182713271a541))).map Grid.toRows)
private def box27919_13_gram9_run0 : Option (Grid 12) := box27919_13_gram9_run0Rows.map Grid.ofRows
private theorem box27919_13_gram9_run0_eq : (box27919_13_gram8_left.bind (run row27919Orientation.signs 26 0x42a9429792b694a642a6a296a295648596a4967365739753945364539253a54395b285b265b27632b2815471437182713271a541)) = box27919_13_gram9_run0 := by decide +kernel

private theorem box27919_13_gram9_run : box27919_13_gram8_left.bind (run row27919Orientation.signs 26 0x42a9429792b694a642a6a296a295648596a4967365739753945364539253a54395b285b265b27632b2815471437182713271a541) = box27919_13_gram9_run0 :=
  box27919_13_gram9_run0_eq

def box27919_13_gram9 : Tree 12 := .close 26 0x42a9429792b694a642a6a296a295648596a4967365739753945364539253a54395b285b265b27632b2815471437182713271a541
private theorem box27919_13_gram9_checked : box27919_13_gram9.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram9_run (by decide +kernel)

private def box27919_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram8_right.bind (run row27919Orientation.signs 19 0x50a4a074a7545073a763a563a543a062635253414031a395a2956073a54354714371a5417031))).map Grid.toRows)
private def box27919_13_gram10_run0 : Option (Grid 12) := box27919_13_gram10_run0Rows.map Grid.ofRows
private theorem box27919_13_gram10_run0_eq : (box27919_13_gram8_right.bind (run row27919Orientation.signs 19 0x50a4a074a7545073a763a563a543a062635253414031a395a2956073a54354714371a5417031)) = box27919_13_gram10_run0 := by decide +kernel

private theorem box27919_13_gram10_run : box27919_13_gram8_right.bind (run row27919Orientation.signs 19 0x50a4a074a7545073a763a563a543a062635253414031a395a2956073a54354714371a5417031) = box27919_13_gram10_run0 :=
  box27919_13_gram10_run0_eq

def box27919_13_gram10 : Tree 12 := .close 19 0x50a4a074a7545073a763a563a543a062635253414031a395a2956073a54354714371a5417031
private theorem box27919_13_gram10_checked : box27919_13_gram10.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram10_run (by decide +kernel)

def box27919_13_gram8 : Tree 12 := .split 33 0x2130a3b964a9a194967397539453925395b26352ba42763232109253425165b22130321063b9528782b5b352b4812130528782b58175967385739173975343713271 1 7 (-122596113657539) box27919_13_gram9 box27919_13_gram10
private theorem box27919_13_gram8_checked : box27919_13_gram8.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram8_run box27919_13_gram8_left_eq box27919_13_gram8_right_eq box27919_13_gram9_checked box27919_13_gram10_checked

def box27919_13_gram6 : Tree 12 := .split 23 0x768363b9967363b973b843b89673975363b9638792b6b37576b2b35232715341b287528782b5b47554714371b751 3 7 (36814302758410) box27919_13_gram7 box27919_13_gram8
private theorem box27919_13_gram6_checked : box27919_13_gram6.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram6_run box27919_13_gram6_left_eq box27919_13_gram6_right_eq box27919_13_gram7_checked box27919_13_gram8_checked

def box27919_13_gram4 : Tree 12 := .split 7 0x96b565b2528782b597b852878573 1 7 (-129982043657727) box27919_13_gram5 box27919_13_gram6
private theorem box27919_13_gram4_checked : box27919_13_gram4.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram4_run box27919_13_gram4_left_eq box27919_13_gram4_right_eq box27919_13_gram5_checked box27919_13_gram6_checked

private def box27919_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram3_right.bind (run row27919Orientation.signs 29 0x8573925370536352532150212130321052878573827353212130321052878573827365b253212130321021306320321097b85287827321733271))).map Grid.toRows)
private def box27919_13_gram11_run0 : Option (Grid 12) := box27919_13_gram11_run0Rows.map Grid.ofRows
private theorem box27919_13_gram11_run0_eq : (box27919_13_gram3_right.bind (run row27919Orientation.signs 29 0x8573925370536352532150212130321052878573827353212130321052878573827365b253212130321021306320321097b85287827321733271)) = box27919_13_gram11_run0 := by decide +kernel

private theorem box27919_13_gram11_run : box27919_13_gram3_right.bind (run row27919Orientation.signs 29 0x8573925370536352532150212130321052878573827353212130321052878573827365b253212130321021306320321097b85287827321733271) = box27919_13_gram11_run0 :=
  box27919_13_gram11_run0_eq

private def box27919_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram11_run0 0 0 1 7 (-129982043657727) false).map Grid.toRows)
private def box27919_13_gram11_left : Option (Grid 12) := box27919_13_gram11_leftRows.map Grid.ofRows
private theorem box27919_13_gram11_left_eq : splitChild? row27919Orientation.signs box27919_13_gram11_run0 0 0 1 7 (-129982043657727) false = box27919_13_gram11_left := by decide +kernel

private def box27919_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram11_run0 0 0 1 7 (-129982043657727) true).map Grid.toRows)
private def box27919_13_gram11_right : Option (Grid 12) := box27919_13_gram11_rightRows.map Grid.ofRows
private theorem box27919_13_gram11_right_eq : splitChild? row27919Orientation.signs box27919_13_gram11_run0 0 0 1 7 (-129982043657727) true = box27919_13_gram11_right := by decide +kernel

private def box27919_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram11_left.bind (run row27919Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27919_13_gram12_run0 : Option (Grid 12) := box27919_13_gram12_run0Rows.map Grid.ofRows
private theorem box27919_13_gram12_run0_eq : (box27919_13_gram11_left.bind (run row27919Orientation.signs 1 0x3271)) = box27919_13_gram12_run0 := by decide +kernel

private theorem box27919_13_gram12_run : box27919_13_gram11_left.bind (run row27919Orientation.signs 1 0x3271) = box27919_13_gram12_run0 :=
  box27919_13_gram12_run0_eq

def box27919_13_gram12 : Tree 12 := .close 1 0x3271
private theorem box27919_13_gram12_checked : box27919_13_gram12.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram12_run (by decide +kernel)

private def box27919_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram11_right.bind (run row27919Orientation.signs 32 0xa174a754a593a193a763a54395b291b2a352763292a5a395a563a543a562a3624350a3b963b9a2b99673b3526352ba4276324251a541532163b9a2b95287a1949673925395b265b291b2ba42b48142518541b3219450b287b475907350739753925395b2915254714371b7517031))).map Grid.toRows)
private def box27919_13_gram13_run0 : Option (Grid 12) := box27919_13_gram13_run0Rows.map Grid.ofRows
private theorem box27919_13_gram13_run0_eq : (box27919_13_gram11_right.bind (run row27919Orientation.signs 32 0xa174a754a593a193a763a54395b291b2a352763292a5a395a563a543a562a3624350a3b963b9a2b99673b3526352ba4276324251a541532163b9a2b95287a1949673925395b265b291b2ba42b48142518541b3219450b287b475907350739753925395b2915254714371b7517031)) = box27919_13_gram13_run0 := by decide +kernel

private def box27919_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram13_run0.bind (run row27919Orientation.signs 23 0xa174a754a593a193a763a54395b291b2a352763292a5a395a563a543a562a3624350a3b963b9a2b99673b3526352))).map Grid.toRows)
private def box27919_13_gram13_run32 : Option (Grid 12) := box27919_13_gram13_run32Rows.map Grid.ofRows
private theorem box27919_13_gram13_run32_eq : (box27919_13_gram13_run0.bind (run row27919Orientation.signs 23 0xa174a754a593a193a763a54395b291b2a352763292a5a395a563a543a562a3624350a3b963b9a2b99673b3526352)) = box27919_13_gram13_run32 := by decide +kernel

private theorem box27919_13_gram13_run : box27919_13_gram11_right.bind (run row27919Orientation.signs 55 0xa174a754a593a193a763a54395b291b2a352763292a5a395a563a543a562a3624350a3b963b9a2b99673b3526352ba4276324251a541532163b9a2b95287a1949673925395b265b291b2ba42b48142518541b3219450b287b475907350739753925395b2915254714371b7517031) = box27919_13_gram13_run32 :=
  run_from_eq row27919Orientation.signs 32 23 0xa174a754a593a193a763a54395b291b2a352763292a5a395a563a543a562a3624350a3b963b9a2b99673b3526352ba4276324251a541532163b9a2b95287a1949673925395b265b291b2ba42b48142518541b3219450b287b475907350739753925395b2915254714371b7517031 box27919_13_gram13_run0_eq (box27919_13_gram13_run32_eq)

def box27919_13_gram13 : Tree 12 := .close 55 0xa174a754a593a193a763a54395b291b2a352763292a5a395a563a543a562a3624350a3b963b9a2b99673b3526352ba4276324251a541532163b9a2b95287a1949673925395b265b291b2ba42b48142518541b3219450b287b475907350739753925395b2915254714371b7517031
private theorem box27919_13_gram13_checked : box27919_13_gram13.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram13_run (by decide +kernel)

def box27919_13_gram11 : Tree 12 := .split 29 0x8573925370536352532150212130321052878573827353212130321052878573827365b253212130321021306320321097b85287827321733271 1 7 (-129982043657727) box27919_13_gram12 box27919_13_gram13
private theorem box27919_13_gram11_checked : box27919_13_gram11.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram11_run box27919_13_gram11_left_eq box27919_13_gram11_right_eq box27919_13_gram12_checked box27919_13_gram13_checked

def box27919_13_gram3 : Tree 12 := .split 0 0x0 3 7 (45470699021474) box27919_13_gram4 box27919_13_gram11
private theorem box27919_13_gram3_checked : box27919_13_gram3.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram3_run box27919_13_gram3_left_eq box27919_13_gram3_right_eq box27919_13_gram4_checked box27919_13_gram11_checked

private def box27919_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram2_right.bind (run row27919Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27919_13_gram14_run0 : Option (Grid 12) := box27919_13_gram14_run0Rows.map Grid.ofRows
private theorem box27919_13_gram14_run0_eq : (box27919_13_gram2_right.bind (run row27919Orientation.signs 3 0x321021733271)) = box27919_13_gram14_run0 := by decide +kernel

private theorem box27919_13_gram14_run : box27919_13_gram2_right.bind (run row27919Orientation.signs 3 0x321021733271) = box27919_13_gram14_run0 :=
  box27919_13_gram14_run0_eq

def box27919_13_gram14 : Tree 12 := .close 3 0x321021733271
private theorem box27919_13_gram14_checked : box27919_13_gram14.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram14_run (by decide +kernel)

def box27919_13_gram2 : Tree 12 := .split 15 0x73214350321021b5b17576b25471b7515021b28771b5b17585b2b7818271 3 7 (63233413803509) box27919_13_gram3 box27919_13_gram14
theorem box27919_13_gram2_checked : box27919_13_gram2.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram2_run box27919_13_gram2_left_eq box27919_13_gram2_right_eq box27919_13_gram3_checked box27919_13_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
