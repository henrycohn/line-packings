module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram645_right.bind (run row27686Orientation.signs 12 0x217321303210217321303210217321303210217332102173))).map Grid.toRows)
private def box27686_15_gram657_run0 : Option (Grid 12) := box27686_15_gram657_run0Rows.map Grid.ofRows
private theorem box27686_15_gram657_run0_eq : (box27686_15_gram645_right.bind (run row27686Orientation.signs 12 0x217321303210217321303210217321303210217332102173)) = box27686_15_gram657_run0 := by decide +kernel

private theorem box27686_15_gram657_run : box27686_15_gram645_right.bind (run row27686Orientation.signs 12 0x217321303210217321303210217321303210217332102173) = box27686_15_gram657_run0 :=
  box27686_15_gram657_run0_eq

private def box27686_15_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram657_run0 0 0 1 10 (91084123580941) false).map Grid.toRows)
private def box27686_15_gram657_left : Option (Grid 12) := box27686_15_gram657_leftRows.map Grid.ofRows
private theorem box27686_15_gram657_left_eq : splitChild? row27686Orientation.signs box27686_15_gram657_run0 0 0 1 10 (91084123580941) false = box27686_15_gram657_left := by decide +kernel

private def box27686_15_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram657_run0 0 0 1 10 (91084123580941) true).map Grid.toRows)
private def box27686_15_gram657_right : Option (Grid 12) := box27686_15_gram657_rightRows.map Grid.ofRows
private theorem box27686_15_gram657_right_eq : splitChild? row27686Orientation.signs box27686_15_gram657_run0 0 0 1 10 (91084123580941) true = box27686_15_gram657_right := by decide +kernel

private def box27686_15_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram657_left.bind (run row27686Orientation.signs 6 0x21303210217375a121303210))).map Grid.toRows)
private def box27686_15_gram658_run0 : Option (Grid 12) := box27686_15_gram658_run0Rows.map Grid.ofRows
private theorem box27686_15_gram658_run0_eq : (box27686_15_gram657_left.bind (run row27686Orientation.signs 6 0x21303210217375a121303210)) = box27686_15_gram658_run0 := by decide +kernel

private theorem box27686_15_gram658_run : box27686_15_gram657_left.bind (run row27686Orientation.signs 6 0x21303210217375a121303210) = box27686_15_gram658_run0 :=
  box27686_15_gram658_run0_eq

private def box27686_15_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram658_run0 0 0 3 7 (51371721832347) false).map Grid.toRows)
private def box27686_15_gram658_left : Option (Grid 12) := box27686_15_gram658_leftRows.map Grid.ofRows
private theorem box27686_15_gram658_left_eq : splitChild? row27686Orientation.signs box27686_15_gram658_run0 0 0 3 7 (51371721832347) false = box27686_15_gram658_left := by decide +kernel

private def box27686_15_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram658_run0 0 0 3 7 (51371721832347) true).map Grid.toRows)
private def box27686_15_gram658_right : Option (Grid 12) := box27686_15_gram658_rightRows.map Grid.ofRows
private theorem box27686_15_gram658_right_eq : splitChild? row27686Orientation.signs box27686_15_gram658_run0 0 0 3 7 (51371721832347) true = box27686_15_gram658_right := by decide +kernel

private def box27686_15_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram658_left.bind (run row27686Orientation.signs 32 0x6153638253826372856276327681867185716371537187617561826152616387618761758273763287a163213210638761a581737632a62186212130321063a861a5a685857387a185a1a621862161a58573a273827381737653635287a1a6212130321061a5817387a1a62161a5a2735273817387a1a6212130321061a5a273a6212130321061a5a27381732173a653635287a12130321052738173217387a12130321021736372a3715371))).map Grid.toRows)
private def box27686_15_gram659_run0 : Option (Grid 12) := box27686_15_gram659_run0Rows.map Grid.ofRows
private theorem box27686_15_gram659_run0_eq : (box27686_15_gram658_left.bind (run row27686Orientation.signs 32 0x6153638253826372856276327681867185716371537187617561826152616387618761758273763287a163213210638761a581737632a62186212130321063a861a5a685857387a185a1a621862161a58573a273827381737653635287a1a6212130321061a5817387a1a62161a5a2735273817387a1a6212130321061a5a273a6212130321061a5a27381732173a653635287a12130321052738173217387a12130321021736372a3715371)) = box27686_15_gram659_run0 := by decide +kernel

private def box27686_15_gram659_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram659_run0.bind (run row27686Orientation.signs 32 0x6153638253826372856276327681867185716371537187617561826152616387618761758273763287a163213210638761a581737632a62186212130321063a861a5a685857387a185a1a621862161a58573a273827381737653635287a1a6212130321061a5817387a1a621))).map Grid.toRows)
private def box27686_15_gram659_run32 : Option (Grid 12) := box27686_15_gram659_run32Rows.map Grid.ofRows
private theorem box27686_15_gram659_run32_eq : (box27686_15_gram659_run0.bind (run row27686Orientation.signs 32 0x6153638253826372856276327681867185716371537187617561826152616387618761758273763287a163213210638761a581737632a62186212130321063a861a5a685857387a185a1a621862161a58573a273827381737653635287a1a6212130321061a5817387a1a621)) = box27686_15_gram659_run32 := by decide +kernel

private def box27686_15_gram659_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram659_run32.bind (run row27686Orientation.signs 22 0x6153638253826372856276327681867185716371537187617561826152616387618761758273763287a16321))).map Grid.toRows)
private def box27686_15_gram659_run64 : Option (Grid 12) := box27686_15_gram659_run64Rows.map Grid.ofRows
private theorem box27686_15_gram659_run64_eq : (box27686_15_gram659_run32.bind (run row27686Orientation.signs 22 0x6153638253826372856276327681867185716371537187617561826152616387618761758273763287a16321)) = box27686_15_gram659_run64 := by decide +kernel

private theorem box27686_15_gram659_run : box27686_15_gram658_left.bind (run row27686Orientation.signs 86 0x6153638253826372856276327681867185716371537187617561826152616387618761758273763287a163213210638761a581737632a62186212130321063a861a5a685857387a185a1a621862161a58573a273827381737653635287a1a6212130321061a5817387a1a62161a5a2735273817387a1a6212130321061a5a273a6212130321061a5a27381732173a653635287a12130321052738173217387a12130321021736372a3715371) = box27686_15_gram659_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x6153638253826372856276327681867185716371537187617561826152616387618761758273763287a163213210638761a581737632a62186212130321063a861a5a685857387a185a1a621862161a58573a273827381737653635287a1a6212130321061a5817387a1a62161a5a2735273817387a1a6212130321061a5a273a6212130321061a5a27381732173a653635287a12130321052738173217387a12130321021736372a3715371 box27686_15_gram659_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x6153638253826372856276327681867185716371537187617561826152616387618761758273763287a163213210638761a581737632a62186212130321063a861a5a685857387a185a1a621862161a58573a273827381737653635287a1a6212130321061a5817387a1a621 box27686_15_gram659_run32_eq (box27686_15_gram659_run64_eq))

def box27686_15_gram659 : Tree 12 := .close 86 0x6153638253826372856276327681867185716371537187617561826152616387618761758273763287a163213210638761a581737632a62186212130321063a861a5a685857387a185a1a621862161a58573a273827381737653635287a1a6212130321061a5817387a1a62161a5a2735273817387a1a6212130321061a5a273a6212130321061a5a27381732173a653635287a12130321052738173217387a12130321021736372a3715371
private theorem box27686_15_gram659_checked : box27686_15_gram659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram658_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram659_run (by decide +kernel)

private def box27686_15_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram658_right.bind (run row27686Orientation.signs 7 0x98308173807387a18173703287a1))).map Grid.toRows)
private def box27686_15_gram660_run0 : Option (Grid 12) := box27686_15_gram660_run0Rows.map Grid.ofRows
private theorem box27686_15_gram660_run0_eq : (box27686_15_gram658_right.bind (run row27686Orientation.signs 7 0x98308173807387a18173703287a1)) = box27686_15_gram660_run0 := by decide +kernel

private theorem box27686_15_gram660_run : box27686_15_gram658_right.bind (run row27686Orientation.signs 7 0x98308173807387a18173703287a1) = box27686_15_gram660_run0 :=
  box27686_15_gram660_run0_eq

private def box27686_15_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram660_run0 0 0 1 7 (-33254500174424) false).map Grid.toRows)
private def box27686_15_gram660_left : Option (Grid 12) := box27686_15_gram660_leftRows.map Grid.ofRows
private theorem box27686_15_gram660_left_eq : splitChild? row27686Orientation.signs box27686_15_gram660_run0 0 0 1 7 (-33254500174424) false = box27686_15_gram660_left := by decide +kernel

private def box27686_15_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram660_run0 0 0 1 7 (-33254500174424) true).map Grid.toRows)
private def box27686_15_gram660_right : Option (Grid 12) := box27686_15_gram660_rightRows.map Grid.ofRows
private theorem box27686_15_gram660_right_eq : splitChild? row27686Orientation.signs box27686_15_gram660_run0 0 0 1 7 (-33254500174424) true = box27686_15_gram660_right := by decide +kernel

private def box27686_15_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram660_left.bind (run row27686Orientation.signs 32 0x7691967196b86197617586739173635276329840321063b996b8b398987184719731903140318621918086a561a5917484939783857382735273817321738073a6537653635287a184a1987153714371973191806320321084a743a791749783527381732173607287a175a1a471a37153717031))).map Grid.toRows)
private def box27686_15_gram661_run0 : Option (Grid 12) := box27686_15_gram661_run0Rows.map Grid.ofRows
private theorem box27686_15_gram661_run0_eq : (box27686_15_gram660_left.bind (run row27686Orientation.signs 32 0x7691967196b86197617586739173635276329840321063b996b8b398987184719731903140318621918086a561a5917484939783857382735273817321738073a6537653635287a184a1987153714371973191806320321084a743a791749783527381732173607287a175a1a471a37153717031)) = box27686_15_gram661_run0 := by decide +kernel

private def box27686_15_gram661_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram661_run0.bind (run row27686Orientation.signs 26 0x7691967196b86197617586739173635276329840321063b996b8b398987184719731903140318621918086a561a5917484939783))).map Grid.toRows)
private def box27686_15_gram661_run32 : Option (Grid 12) := box27686_15_gram661_run32Rows.map Grid.ofRows
private theorem box27686_15_gram661_run32_eq : (box27686_15_gram661_run0.bind (run row27686Orientation.signs 26 0x7691967196b86197617586739173635276329840321063b996b8b398987184719731903140318621918086a561a5917484939783)) = box27686_15_gram661_run32 := by decide +kernel

private theorem box27686_15_gram661_run : box27686_15_gram660_left.bind (run row27686Orientation.signs 58 0x7691967196b86197617586739173635276329840321063b996b8b398987184719731903140318621918086a561a5917484939783857382735273817321738073a6537653635287a184a1987153714371973191806320321084a743a791749783527381732173607287a175a1a471a37153717031) = box27686_15_gram661_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x7691967196b86197617586739173635276329840321063b996b8b398987184719731903140318621918086a561a5917484939783857382735273817321738073a6537653635287a184a1987153714371973191806320321084a743a791749783527381732173607287a175a1a471a37153717031 box27686_15_gram661_run0_eq (box27686_15_gram661_run32_eq)

def box27686_15_gram661 : Tree 12 := .close 58 0x7691967196b86197617586739173635276329840321063b996b8b398987184719731903140318621918086a561a5917484939783857382735273817321738073a6537653635287a184a1987153714371973191806320321084a743a791749783527381732173607287a175a1a471a37153717031
private theorem box27686_15_gram661_checked : box27686_15_gram661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram660_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram661_run (by decide +kernel)

private def box27686_15_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram660_right.bind (run row27686Orientation.signs 32 0x2186617582658573827352636182763287a18671826186217621321063a86187a68561758573827352738571a621862176212130321061a5a2738173a6537653635287a153712130632032108273527381732173607287a175a1a37153717031))).map Grid.toRows)
private def box27686_15_gram662_run0 : Option (Grid 12) := box27686_15_gram662_run0Rows.map Grid.ofRows
private theorem box27686_15_gram662_run0_eq : (box27686_15_gram660_right.bind (run row27686Orientation.signs 32 0x2186617582658573827352636182763287a18671826186217621321063a86187a68561758573827352738571a621862176212130321061a5a2738173a6537653635287a153712130632032108273527381732173607287a175a1a37153717031)) = box27686_15_gram662_run0 := by decide +kernel

private def box27686_15_gram662_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram662_run0.bind (run row27686Orientation.signs 16 0x2186617582658573827352636182763287a18671826186217621321063a86187))).map Grid.toRows)
private def box27686_15_gram662_run32 : Option (Grid 12) := box27686_15_gram662_run32Rows.map Grid.ofRows
private theorem box27686_15_gram662_run32_eq : (box27686_15_gram662_run0.bind (run row27686Orientation.signs 16 0x2186617582658573827352636182763287a18671826186217621321063a86187)) = box27686_15_gram662_run32 := by decide +kernel

private theorem box27686_15_gram662_run : box27686_15_gram660_right.bind (run row27686Orientation.signs 48 0x2186617582658573827352636182763287a18671826186217621321063a86187a68561758573827352738571a621862176212130321061a5a2738173a6537653635287a153712130632032108273527381732173607287a175a1a37153717031) = box27686_15_gram662_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x2186617582658573827352636182763287a18671826186217621321063a86187a68561758573827352738571a621862176212130321061a5a2738173a6537653635287a153712130632032108273527381732173607287a175a1a37153717031 box27686_15_gram662_run0_eq (box27686_15_gram662_run32_eq)

def box27686_15_gram662 : Tree 12 := .close 48 0x2186617582658573827352636182763287a18671826186217621321063a86187a68561758573827352738571a621862176212130321061a5a2738173a6537653635287a153712130632032108273527381732173607287a175a1a37153717031
private theorem box27686_15_gram662_checked : box27686_15_gram662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram660_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram662_run (by decide +kernel)

def box27686_15_gram660 : Tree 12 := .split 7 0x98308173807387a18173703287a1 1 7 (-33254500174424) box27686_15_gram661 box27686_15_gram662
private theorem box27686_15_gram660_checked : box27686_15_gram660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram658_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram660_run box27686_15_gram660_left_eq box27686_15_gram660_right_eq box27686_15_gram661_checked box27686_15_gram662_checked

def box27686_15_gram658 : Tree 12 := .split 6 0x21303210217375a121303210 3 7 (51371721832347) box27686_15_gram659 box27686_15_gram660
private theorem box27686_15_gram658_checked : box27686_15_gram658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram657_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram658_run box27686_15_gram658_left_eq box27686_15_gram658_right_eq box27686_15_gram659_checked box27686_15_gram660_checked

private def box27686_15_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram657_right.bind (run row27686Orientation.signs 5 0x537187a375a1a471a371))).map Grid.toRows)
private def box27686_15_gram663_run0 : Option (Grid 12) := box27686_15_gram663_run0Rows.map Grid.ofRows
private theorem box27686_15_gram663_run0_eq : (box27686_15_gram657_right.bind (run row27686Orientation.signs 5 0x537187a375a1a471a371)) = box27686_15_gram663_run0 := by decide +kernel

private theorem box27686_15_gram663_run : box27686_15_gram657_right.bind (run row27686Orientation.signs 5 0x537187a375a1a471a371) = box27686_15_gram663_run0 :=
  box27686_15_gram663_run0_eq

private def box27686_15_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram663_run0 0 0 3 7 (51371721832347) false).map Grid.toRows)
private def box27686_15_gram663_left : Option (Grid 12) := box27686_15_gram663_leftRows.map Grid.ofRows
private theorem box27686_15_gram663_left_eq : splitChild? row27686Orientation.signs box27686_15_gram663_run0 0 0 3 7 (51371721832347) false = box27686_15_gram663_left := by decide +kernel

private def box27686_15_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram663_run0 0 0 3 7 (51371721832347) true).map Grid.toRows)
private def box27686_15_gram663_right : Option (Grid 12) := box27686_15_gram663_rightRows.map Grid.ofRows
private theorem box27686_15_gram663_right_eq : splitChild? row27686Orientation.signs box27686_15_gram663_run0 0 0 3 7 (51371721832347) true = box27686_15_gram663_right := by decide +kernel

private def box27686_15_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram663_left.bind (run row27686Orientation.signs 32 0x817361a587a1a6212130321061a5817387a1a6212130321061a5a273817387a1a6212130321061a5a273827381732173a6537653635287a140312130321043a7527381732173637287a1a3715371))).map Grid.toRows)
private def box27686_15_gram664_run0 : Option (Grid 12) := box27686_15_gram664_run0Rows.map Grid.ofRows
private theorem box27686_15_gram664_run0_eq : (box27686_15_gram663_left.bind (run row27686Orientation.signs 32 0x817361a587a1a6212130321061a5817387a1a6212130321061a5a273817387a1a6212130321061a5a273827381732173a6537653635287a140312130321043a7527381732173637287a1a3715371)) = box27686_15_gram664_run0 := by decide +kernel

private def box27686_15_gram664_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram664_run0.bind (run row27686Orientation.signs 7 0x817361a587a1a6212130321061a5))).map Grid.toRows)
private def box27686_15_gram664_run32 : Option (Grid 12) := box27686_15_gram664_run32Rows.map Grid.ofRows
private theorem box27686_15_gram664_run32_eq : (box27686_15_gram664_run0.bind (run row27686Orientation.signs 7 0x817361a587a1a6212130321061a5)) = box27686_15_gram664_run32 := by decide +kernel

private theorem box27686_15_gram664_run : box27686_15_gram663_left.bind (run row27686Orientation.signs 39 0x817361a587a1a6212130321061a5817387a1a6212130321061a5a273817387a1a6212130321061a5a273827381732173a6537653635287a140312130321043a7527381732173637287a1a3715371) = box27686_15_gram664_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x817361a587a1a6212130321061a5817387a1a6212130321061a5a273817387a1a6212130321061a5a273827381732173a6537653635287a140312130321043a7527381732173637287a1a3715371 box27686_15_gram664_run0_eq (box27686_15_gram664_run32_eq)

private def box27686_15_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram664_run32 0 0 1 7 (-33254500174424) false).map Grid.toRows)
private def box27686_15_gram664_left : Option (Grid 12) := box27686_15_gram664_leftRows.map Grid.ofRows
private theorem box27686_15_gram664_left_eq : splitChild? row27686Orientation.signs box27686_15_gram664_run32 0 0 1 7 (-33254500174424) false = box27686_15_gram664_left := by decide +kernel

private def box27686_15_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram664_run32 0 0 1 7 (-33254500174424) true).map Grid.toRows)
private def box27686_15_gram664_right : Option (Grid 12) := box27686_15_gram664_rightRows.map Grid.ofRows
private theorem box27686_15_gram664_right_eq : splitChild? row27686Orientation.signs box27686_15_gram664_run32 0 0 1 7 (-33254500174424) true = box27686_15_gram664_right := by decide +kernel

private def box27686_15_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram664_left.bind (run row27686Orientation.signs 32 0x32656394649364819671847164719731632196b863a864a561a5a6858493857352738173914387a184a18571547153714371a6218621984084a743a76175a27382738173807387a175a1a4718471a3718261703186217621))).map Grid.toRows)
private def box27686_15_gram665_run0 : Option (Grid 12) := box27686_15_gram665_run0Rows.map Grid.ofRows
private theorem box27686_15_gram665_run0_eq : (box27686_15_gram664_left.bind (run row27686Orientation.signs 32 0x32656394649364819671847164719731632196b863a864a561a5a6858493857352738173914387a184a18571547153714371a6218621984084a743a76175a27382738173807387a175a1a4718471a3718261703186217621)) = box27686_15_gram665_run0 := by decide +kernel

private def box27686_15_gram665_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram665_run0.bind (run row27686Orientation.signs 12 0x32656394649364819671847164719731632196b863a864a5))).map Grid.toRows)
private def box27686_15_gram665_run32 : Option (Grid 12) := box27686_15_gram665_run32Rows.map Grid.ofRows
private theorem box27686_15_gram665_run32_eq : (box27686_15_gram665_run0.bind (run row27686Orientation.signs 12 0x32656394649364819671847164719731632196b863a864a5)) = box27686_15_gram665_run32 := by decide +kernel

private theorem box27686_15_gram665_run : box27686_15_gram664_left.bind (run row27686Orientation.signs 44 0x32656394649364819671847164719731632196b863a864a561a5a6858493857352738173914387a184a18571547153714371a6218621984084a743a76175a27382738173807387a175a1a4718471a3718261703186217621) = box27686_15_gram665_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x32656394649364819671847164719731632196b863a864a561a5a6858493857352738173914387a184a18571547153714371a6218621984084a743a76175a27382738173807387a175a1a4718471a3718261703186217621 box27686_15_gram665_run0_eq (box27686_15_gram665_run32_eq)

def box27686_15_gram665 : Tree 12 := .close 44 0x32656394649364819671847164719731632196b863a864a561a5a6858493857352738173914387a184a18571547153714371a6218621984084a743a76175a27382738173807387a175a1a4718471a3718261703186217621
private theorem box27686_15_gram665_checked : box27686_15_gram665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram664_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram665_run (by decide +kernel)

private def box27686_15_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram664_right.bind (run row27686Orientation.signs 28 0x1032326163b8b3a6ba86617575a3a382a681a671867163715371826176212130321063a86175a2738173217387a175a1a6718671a3717621))).map Grid.toRows)
private def box27686_15_gram666_run0 : Option (Grid 12) := box27686_15_gram666_run0Rows.map Grid.ofRows
private theorem box27686_15_gram666_run0_eq : (box27686_15_gram664_right.bind (run row27686Orientation.signs 28 0x1032326163b8b3a6ba86617575a3a382a681a671867163715371826176212130321063a86175a2738173217387a175a1a6718671a3717621)) = box27686_15_gram666_run0 := by decide +kernel

private theorem box27686_15_gram666_run : box27686_15_gram664_right.bind (run row27686Orientation.signs 28 0x1032326163b8b3a6ba86617575a3a382a681a671867163715371826176212130321063a86175a2738173217387a175a1a6718671a3717621) = box27686_15_gram666_run0 :=
  box27686_15_gram666_run0_eq

def box27686_15_gram666 : Tree 12 := .close 28 0x1032326163b8b3a6ba86617575a3a382a681a671867163715371826176212130321063a86175a2738173217387a175a1a6718671a3717621
private theorem box27686_15_gram666_checked : box27686_15_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram664_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram666_run (by decide +kernel)

def box27686_15_gram664 : Tree 12 := .split 39 0x817361a587a1a6212130321061a5817387a1a6212130321061a5a273817387a1a6212130321061a5a273827381732173a6537653635287a140312130321043a7527381732173637287a1a3715371 1 7 (-33254500174424) box27686_15_gram665 box27686_15_gram666
private theorem box27686_15_gram664_checked : box27686_15_gram664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram663_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram664_run box27686_15_gram664_left_eq box27686_15_gram664_right_eq box27686_15_gram665_checked box27686_15_gram666_checked

private def box27686_15_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram663_right.bind (run row27686Orientation.signs 10 0x5273817387a16320321081732173607287a17031))).map Grid.toRows)
private def box27686_15_gram667_run0 : Option (Grid 12) := box27686_15_gram667_run0Rows.map Grid.ofRows
private theorem box27686_15_gram667_run0_eq : (box27686_15_gram663_right.bind (run row27686Orientation.signs 10 0x5273817387a16320321081732173607287a17031)) = box27686_15_gram667_run0 := by decide +kernel

private theorem box27686_15_gram667_run : box27686_15_gram663_right.bind (run row27686Orientation.signs 10 0x5273817387a16320321081732173607287a17031) = box27686_15_gram667_run0 :=
  box27686_15_gram667_run0_eq

private def box27686_15_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram667_run0 0 0 1 7 (-33254500174424) false).map Grid.toRows)
private def box27686_15_gram667_left : Option (Grid 12) := box27686_15_gram667_leftRows.map Grid.ofRows
private theorem box27686_15_gram667_left_eq : splitChild? row27686Orientation.signs box27686_15_gram667_run0 0 0 1 7 (-33254500174424) false = box27686_15_gram667_left := by decide +kernel

private def box27686_15_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram667_run0 0 0 1 7 (-33254500174424) true).map Grid.toRows)
private def box27686_15_gram667_right : Option (Grid 12) := box27686_15_gram667_rightRows.map Grid.ofRows
private theorem box27686_15_gram667_right_eq : splitChild? row27686Orientation.signs box27686_15_gram667_run0 0 0 1 7 (-33254500174424) true = box27686_15_gram667_right := by decide +kernel

private def box27686_15_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram667_left.bind (run row27686Orientation.signs 32 0x826186b996b898b66175827387a1967186217621984096b861a597838273817387a184a1a62186219840321061a5827381732173807387a184a1a621914061a58493a27397314031a6219840321061a584938473a27381732173a65376539143635287a1537143719830321043a7527381732173807387a175a1a471a37153717031))).map Grid.toRows)
private def box27686_15_gram668_run0 : Option (Grid 12) := box27686_15_gram668_run0Rows.map Grid.ofRows
private theorem box27686_15_gram668_run0_eq : (box27686_15_gram667_left.bind (run row27686Orientation.signs 32 0x826186b996b898b66175827387a1967186217621984096b861a597838273817387a184a1a62186219840321061a5827381732173807387a184a1a621914061a58493a27397314031a6219840321061a584938473a27381732173a65376539143635287a1537143719830321043a7527381732173807387a175a1a471a37153717031)) = box27686_15_gram668_run0 := by decide +kernel

private def box27686_15_gram668_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram668_run0.bind (run row27686Orientation.signs 32 0x826186b996b898b66175827387a1967186217621984096b861a597838273817387a184a1a62186219840321061a5827381732173807387a184a1a621914061a58493))).map Grid.toRows)
private def box27686_15_gram668_run32 : Option (Grid 12) := box27686_15_gram668_run32Rows.map Grid.ofRows
private theorem box27686_15_gram668_run32_eq : (box27686_15_gram668_run0.bind (run row27686Orientation.signs 32 0x826186b996b898b66175827387a1967186217621984096b861a597838273817387a184a1a62186219840321061a5827381732173807387a184a1a621914061a58493)) = box27686_15_gram668_run32 := by decide +kernel

private def box27686_15_gram668_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram668_run32.bind (run row27686Orientation.signs 1 0x8261))).map Grid.toRows)
private def box27686_15_gram668_run64 : Option (Grid 12) := box27686_15_gram668_run64Rows.map Grid.ofRows
private theorem box27686_15_gram668_run64_eq : (box27686_15_gram668_run32.bind (run row27686Orientation.signs 1 0x8261)) = box27686_15_gram668_run64 := by decide +kernel

private theorem box27686_15_gram668_run : box27686_15_gram667_left.bind (run row27686Orientation.signs 65 0x826186b996b898b66175827387a1967186217621984096b861a597838273817387a184a1a62186219840321061a5827381732173807387a184a1a621914061a58493a27397314031a6219840321061a584938473a27381732173a65376539143635287a1537143719830321043a7527381732173807387a175a1a471a37153717031) = box27686_15_gram668_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x826186b996b898b66175827387a1967186217621984096b861a597838273817387a184a1a62186219840321061a5827381732173807387a184a1a621914061a58493a27397314031a6219840321061a584938473a27381732173a65376539143635287a1537143719830321043a7527381732173807387a175a1a471a37153717031 box27686_15_gram668_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x826186b996b898b66175827387a1967186217621984096b861a597838273817387a184a1a62186219840321061a5827381732173807387a184a1a621914061a58493 box27686_15_gram668_run32_eq (box27686_15_gram668_run64_eq))

def box27686_15_gram668 : Tree 12 := .close 65 0x826186b996b898b66175827387a1967186217621984096b861a597838273817387a184a1a62186219840321061a5827381732173807387a184a1a621914061a58493a27397314031a6219840321061a584938473a27381732173a65376539143635287a1537143719830321043a7527381732173807387a175a1a471a37153717031
private theorem box27686_15_gram668_checked : box27686_15_gram668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram667_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram668_run (by decide +kernel)

private def box27686_15_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram667_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6867163717621984096402130321096b8b3a863a884a7ba8664a561a56175817380736072873287a1a6817681a67186716471826176219840a685617585738173807387a18671857176212130321084a761a5817387a153714031a6212130321043a761a5a273827381732173a6537653635287a175a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_15_gram669_run0 : Option (Grid 12) := box27686_15_gram669_run0Rows.map Grid.ofRows
private theorem box27686_15_gram669_run0_eq : (box27686_15_gram667_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6867163717621984096402130321096b8b3a863a884a7ba8664a561a56175817380736072873287a1a6817681a67186716471826176219840a685617585738173807387a18671857176212130321084a761a5817387a153714031a6212130321043a761a5a273827381732173a6537653635287a175a1a4715471a371537143717031)) = box27686_15_gram669_run0 := by decide +kernel

private def box27686_15_gram669_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram669_run0.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6867163717621984096402130321096b8b3a863a884a7ba8664a561a56175817380736072873287a1a6817681a67186716471826176219840a6856175857381738073))).map Grid.toRows)
private def box27686_15_gram669_run32 : Option (Grid 12) := box27686_15_gram669_run32Rows.map Grid.ofRows
private theorem box27686_15_gram669_run32_eq : (box27686_15_gram669_run0.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6867163717621984096402130321096b8b3a863a884a7ba8664a561a56175817380736072873287a1a6817681a67186716471826176219840a6856175857381738073)) = box27686_15_gram669_run32 := by decide +kernel

private def box27686_15_gram669_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram669_run32.bind (run row27686Orientation.signs 5 0x63b996b898b6b3a68671))).map Grid.toRows)
private def box27686_15_gram669_run64 : Option (Grid 12) := box27686_15_gram669_run64Rows.map Grid.ofRows
private theorem box27686_15_gram669_run64_eq : (box27686_15_gram669_run32.bind (run row27686Orientation.signs 5 0x63b996b898b6b3a68671)) = box27686_15_gram669_run64 := by decide +kernel

private theorem box27686_15_gram669_run : box27686_15_gram667_right.bind (run row27686Orientation.signs 69 0x63b996b898b6b3a6867163717621984096402130321096b8b3a863a884a7ba8664a561a56175817380736072873287a1a6817681a67186716471826176219840a685617585738173807387a18671857176212130321084a761a5817387a153714031a6212130321043a761a5a273827381732173a6537653635287a175a1a4715471a371537143717031) = box27686_15_gram669_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x63b996b898b6b3a6867163717621984096402130321096b8b3a863a884a7ba8664a561a56175817380736072873287a1a6817681a67186716471826176219840a685617585738173807387a18671857176212130321084a761a5817387a153714031a6212130321043a761a5a273827381732173a6537653635287a175a1a4715471a371537143717031 box27686_15_gram669_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x63b996b898b6b3a6867163717621984096402130321096b8b3a863a884a7ba8664a561a56175817380736072873287a1a6817681a67186716471826176219840a6856175857381738073 box27686_15_gram669_run32_eq (box27686_15_gram669_run64_eq))

def box27686_15_gram669 : Tree 12 := .close 69 0x63b996b898b6b3a6867163717621984096402130321096b8b3a863a884a7ba8664a561a56175817380736072873287a1a6817681a67186716471826176219840a685617585738173807387a18671857176212130321084a761a5817387a153714031a6212130321043a761a5a273827381732173a6537653635287a175a1a4715471a371537143717031
private theorem box27686_15_gram669_checked : box27686_15_gram669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram667_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram669_run (by decide +kernel)

def box27686_15_gram667 : Tree 12 := .split 10 0x5273817387a16320321081732173607287a17031 1 7 (-33254500174424) box27686_15_gram668 box27686_15_gram669
private theorem box27686_15_gram667_checked : box27686_15_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram663_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram667_run box27686_15_gram667_left_eq box27686_15_gram667_right_eq box27686_15_gram668_checked box27686_15_gram669_checked

def box27686_15_gram663 : Tree 12 := .split 5 0x537187a375a1a471a371 3 7 (51371721832347) box27686_15_gram664 box27686_15_gram667
private theorem box27686_15_gram663_checked : box27686_15_gram663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram657_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram663_run box27686_15_gram663_left_eq box27686_15_gram663_right_eq box27686_15_gram664_checked box27686_15_gram667_checked

def box27686_15_gram657 : Tree 12 := .split 12 0x217321303210217321303210217321303210217332102173 1 10 (91084123580941) box27686_15_gram658 box27686_15_gram663
theorem box27686_15_gram657_checked : box27686_15_gram657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram645_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram657_run box27686_15_gram657_left_eq box27686_15_gram657_right_eq box27686_15_gram658_checked box27686_15_gram663_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
