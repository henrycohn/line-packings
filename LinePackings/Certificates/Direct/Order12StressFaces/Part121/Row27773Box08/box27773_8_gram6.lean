module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box08.Bounds

/-! # Gram checks for row 27773 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27773_8_gram6_run : box27773_8_gram2_right.bind (run row27773Orientation.signs 0 0x0) = box27773_8_gram2_right :=
  run_from_zero row27773Orientation.signs 0 box27773_8_gram2_right

private def box27773_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram2_right 0 0 1 2 (54873979622446) false).map Grid.toRows)
private def box27773_8_gram6_left : Option (Grid 12) := box27773_8_gram6_leftRows.map Grid.ofRows
private theorem box27773_8_gram6_left_eq : splitChild? row27773Orientation.signs box27773_8_gram2_right 0 0 1 2 (54873979622446) false = box27773_8_gram6_left := by decide +kernel

private def box27773_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram2_right 0 0 1 2 (54873979622446) true).map Grid.toRows)
private def box27773_8_gram6_right : Option (Grid 12) := box27773_8_gram6_rightRows.map Grid.ofRows
private theorem box27773_8_gram6_right_eq : splitChild? row27773Orientation.signs box27773_8_gram2_right 0 0 1 2 (54873979622446) true = box27773_8_gram6_right := by decide +kernel

private def box27773_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram6_left.bind (run row27773Orientation.signs 3 0x764250215210))).map Grid.toRows)
private def box27773_8_gram7_run0 : Option (Grid 12) := box27773_8_gram7_run0Rows.map Grid.ofRows
private theorem box27773_8_gram7_run0_eq : (box27773_8_gram6_left.bind (run row27773Orientation.signs 3 0x764250215210)) = box27773_8_gram7_run0 := by decide +kernel

private theorem box27773_8_gram7_run : box27773_8_gram6_left.bind (run row27773Orientation.signs 3 0x764250215210) = box27773_8_gram7_run0 :=
  box27773_8_gram7_run0_eq

private def box27773_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram7_run0 0 0 0 5 (95381888415088) false).map Grid.toRows)
private def box27773_8_gram7_left : Option (Grid 12) := box27773_8_gram7_leftRows.map Grid.ofRows
private theorem box27773_8_gram7_left_eq : splitChild? row27773Orientation.signs box27773_8_gram7_run0 0 0 0 5 (95381888415088) false = box27773_8_gram7_left := by decide +kernel

private def box27773_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram7_run0 0 0 0 5 (95381888415088) true).map Grid.toRows)
private def box27773_8_gram7_right : Option (Grid 12) := box27773_8_gram7_rightRows.map Grid.ofRows
private theorem box27773_8_gram7_right_eq : splitChild? row27773Orientation.signs box27773_8_gram7_run0 0 0 0 5 (95381888415088) true = box27773_8_gram7_right := by decide +kernel

private def box27773_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram7_left.bind (run row27773Orientation.signs 32 0x64b9b4868476b8a586a5a674b5649654b593b4936472b362863276328532a78182714251a450325021509540a475a465b2647354715486539053647263726352a05285327532a281827143514251a0514051752173215321502143503250215095405210))).map Grid.toRows)
private def box27773_8_gram8_run0 : Option (Grid 12) := box27773_8_gram8_run0Rows.map Grid.ofRows
private theorem box27773_8_gram8_run0_eq : (box27773_8_gram7_left.bind (run row27773Orientation.signs 32 0x64b9b4868476b8a586a5a674b5649654b593b4936472b362863276328532a78182714251a450325021509540a475a465b2647354715486539053647263726352a05285327532a281827143514251a0514051752173215321502143503250215095405210)) = box27773_8_gram8_run0 := by decide +kernel

private def box27773_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram8_run0.bind (run row27773Orientation.signs 18 0x64b9b4868476b8a586a5a674b5649654b593b4936472b362863276328532a78182714251))).map Grid.toRows)
private def box27773_8_gram8_run32 : Option (Grid 12) := box27773_8_gram8_run32Rows.map Grid.ofRows
private theorem box27773_8_gram8_run32_eq : (box27773_8_gram8_run0.bind (run row27773Orientation.signs 18 0x64b9b4868476b8a586a5a674b5649654b593b4936472b362863276328532a78182714251)) = box27773_8_gram8_run32 := by decide +kernel

private theorem box27773_8_gram8_run : box27773_8_gram7_left.bind (run row27773Orientation.signs 50 0x64b9b4868476b8a586a5a674b5649654b593b4936472b362863276328532a78182714251a450325021509540a475a465b2647354715486539053647263726352a05285327532a281827143514251a0514051752173215321502143503250215095405210) = box27773_8_gram8_run32 :=
  run_from_eq row27773Orientation.signs 32 18 0x64b9b4868476b8a586a5a674b5649654b593b4936472b362863276328532a78182714251a450325021509540a475a465b2647354715486539053647263726352a05285327532a281827143514251a0514051752173215321502143503250215095405210 box27773_8_gram8_run0_eq (box27773_8_gram8_run32_eq)

def box27773_8_gram8 : Tree 12 := .close 50 0x64b9b4868476b8a586a5a674b5649654b593b4936472b362863276328532a78182714251a450325021509540a475a465b2647354715486539053647263726352a05285327532a281827143514251a0514051752173215321502143503250215095405210
private theorem box27773_8_gram8_checked : box27773_8_gram8.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box27773_8_gram8_run (by decide +kernel)

private def box27773_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram7_right.bind (run row27773Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27773_8_gram9_run0 : Option (Grid 12) := box27773_8_gram9_run0Rows.map Grid.ofRows
private theorem box27773_8_gram9_run0_eq : (box27773_8_gram7_right.bind (run row27773Orientation.signs 1 0x4051)) = box27773_8_gram9_run0 := by decide +kernel

private theorem box27773_8_gram9_run : box27773_8_gram7_right.bind (run row27773Orientation.signs 1 0x4051) = box27773_8_gram9_run0 :=
  box27773_8_gram9_run0_eq

private def box27773_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram9_run0 0 0 1 2 (38552507010269) false).map Grid.toRows)
private def box27773_8_gram9_left : Option (Grid 12) := box27773_8_gram9_leftRows.map Grid.ofRows
private theorem box27773_8_gram9_left_eq : splitChild? row27773Orientation.signs box27773_8_gram9_run0 0 0 1 2 (38552507010269) false = box27773_8_gram9_left := by decide +kernel

private def box27773_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram9_run0 0 0 1 2 (38552507010269) true).map Grid.toRows)
private def box27773_8_gram9_right : Option (Grid 12) := box27773_8_gram9_rightRows.map Grid.ofRows
private theorem box27773_8_gram9_right_eq : splitChild? row27773Orientation.signs box27773_8_gram9_run0 0 0 1 2 (38552507010269) true = box27773_8_gram9_right := by decide +kernel

private def box27773_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram9_left.bind (run row27773Orientation.signs 3 0x647242515210))).map Grid.toRows)
private def box27773_8_gram10_run0 : Option (Grid 12) := box27773_8_gram10_run0Rows.map Grid.ofRows
private theorem box27773_8_gram10_run0_eq : (box27773_8_gram9_left.bind (run row27773Orientation.signs 3 0x647242515210)) = box27773_8_gram10_run0 := by decide +kernel

private theorem box27773_8_gram10_run : box27773_8_gram9_left.bind (run row27773Orientation.signs 3 0x647242515210) = box27773_8_gram10_run0 :=
  box27773_8_gram10_run0_eq

def box27773_8_gram10 : Tree 12 := .close 3 0x647242515210
private theorem box27773_8_gram10_checked : box27773_8_gram10.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box27773_8_gram10_run (by decide +kernel)

private def box27773_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram9_right.bind (run row27773Orientation.signs 12 0xa0659053a640a065a421a0216472a2818271425153213210))).map Grid.toRows)
private def box27773_8_gram11_run0 : Option (Grid 12) := box27773_8_gram11_run0Rows.map Grid.ofRows
private theorem box27773_8_gram11_run0_eq : (box27773_8_gram9_right.bind (run row27773Orientation.signs 12 0xa0659053a640a065a421a0216472a2818271425153213210)) = box27773_8_gram11_run0 := by decide +kernel

private theorem box27773_8_gram11_run : box27773_8_gram9_right.bind (run row27773Orientation.signs 12 0xa0659053a640a065a421a0216472a2818271425153213210) = box27773_8_gram11_run0 :=
  box27773_8_gram11_run0_eq

private def box27773_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram11_run0 0 0 0 5 (106107705682251) false).map Grid.toRows)
private def box27773_8_gram11_left : Option (Grid 12) := box27773_8_gram11_leftRows.map Grid.ofRows
private theorem box27773_8_gram11_left_eq : splitChild? row27773Orientation.signs box27773_8_gram11_run0 0 0 0 5 (106107705682251) false = box27773_8_gram11_left := by decide +kernel

private def box27773_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram11_run0 0 0 0 5 (106107705682251) true).map Grid.toRows)
private def box27773_8_gram11_right : Option (Grid 12) := box27773_8_gram11_rightRows.map Grid.ofRows
private theorem box27773_8_gram11_right_eq : splitChild? row27773Orientation.signs box27773_8_gram11_run0 0 0 0 5 (106107705682251) true = box27773_8_gram11_right := by decide +kernel

private def box27773_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram11_left.bind (run row27773Orientation.signs 32 0xa82121a0a120a210a0b9a9b6b06490536072b062a952813282a1a2818271a0217021b490a64096409540a2b6b2a5a065b0647154b59392539053b492b362b062a152a0527532813282a1a281827175217321a6409540a2b64276715492539053637260727632753281328271752173217021a450a6409540a065b264715490536472637260726352605270427532703242514051752173215321a450325095405210))).map Grid.toRows)
private def box27773_8_gram12_run0 : Option (Grid 12) := box27773_8_gram12_run0Rows.map Grid.ofRows
private theorem box27773_8_gram12_run0_eq : (box27773_8_gram11_left.bind (run row27773Orientation.signs 32 0xa82121a0a120a210a0b9a9b6b06490536072b062a952813282a1a2818271a0217021b490a64096409540a2b6b2a5a065b0647154b59392539053b492b362b062a152a0527532813282a1a281827175217321a6409540a2b64276715492539053637260727632753281328271752173217021a450a6409540a065b264715490536472637260726352605270427532703242514051752173215321a450325095405210)) = box27773_8_gram12_run0 := by decide +kernel

private def box27773_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram12_run0.bind (run row27773Orientation.signs 32 0xa82121a0a120a210a0b9a9b6b06490536072b062a952813282a1a2818271a0217021b490a64096409540a2b6b2a5a065b0647154b59392539053b492b362b062a152a0527532813282a1a281827175217321a6409540a2b642767154925390536372))).map Grid.toRows)
private def box27773_8_gram12_run32 : Option (Grid 12) := box27773_8_gram12_run32Rows.map Grid.ofRows
private theorem box27773_8_gram12_run32_eq : (box27773_8_gram12_run0.bind (run row27773Orientation.signs 32 0xa82121a0a120a210a0b9a9b6b06490536072b062a952813282a1a2818271a0217021b490a64096409540a2b6b2a5a065b0647154b59392539053b492b362b062a152a0527532813282a1a281827175217321a6409540a2b642767154925390536372)) = box27773_8_gram12_run32 := by decide +kernel

private def box27773_8_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram12_run32.bind (run row27773Orientation.signs 17 0xa82121a0a120a210a0b9a9b6b06490536072b062a952813282a1a2818271a0217021))).map Grid.toRows)
private def box27773_8_gram12_run64 : Option (Grid 12) := box27773_8_gram12_run64Rows.map Grid.ofRows
private theorem box27773_8_gram12_run64_eq : (box27773_8_gram12_run32.bind (run row27773Orientation.signs 17 0xa82121a0a120a210a0b9a9b6b06490536072b062a952813282a1a2818271a0217021)) = box27773_8_gram12_run64 := by decide +kernel

private theorem box27773_8_gram12_run : box27773_8_gram11_left.bind (run row27773Orientation.signs 81 0xa82121a0a120a210a0b9a9b6b06490536072b062a952813282a1a2818271a0217021b490a64096409540a2b6b2a5a065b0647154b59392539053b492b362b062a152a0527532813282a1a281827175217321a6409540a2b64276715492539053637260727632753281328271752173217021a450a6409540a065b264715490536472637260726352605270427532703242514051752173215321a450325095405210) = box27773_8_gram12_run64 :=
  run_from_eq row27773Orientation.signs 32 49 0xa82121a0a120a210a0b9a9b6b06490536072b062a952813282a1a2818271a0217021b490a64096409540a2b6b2a5a065b0647154b59392539053b492b362b062a152a0527532813282a1a281827175217321a6409540a2b64276715492539053637260727632753281328271752173217021a450a6409540a065b264715490536472637260726352605270427532703242514051752173215321a450325095405210 box27773_8_gram12_run0_eq (run_from_eq row27773Orientation.signs 32 17 0xa82121a0a120a210a0b9a9b6b06490536072b062a952813282a1a2818271a0217021b490a64096409540a2b6b2a5a065b0647154b59392539053b492b362b062a152a0527532813282a1a281827175217321a6409540a2b642767154925390536372 box27773_8_gram12_run32_eq (box27773_8_gram12_run64_eq))

def box27773_8_gram12 : Tree 12 := .close 81 0xa82121a0a120a210a0b9a9b6b06490536072b062a952813282a1a2818271a0217021b490a64096409540a2b6b2a5a065b0647154b59392539053b492b362b062a152a0527532813282a1a281827175217321a6409540a2b64276715492539053637260727632753281328271752173217021a450a6409540a065b264715490536472637260726352605270427532703242514051752173215321a450325095405210
private theorem box27773_8_gram12_checked : box27773_8_gram12.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box27773_8_gram12_run (by decide +kernel)

private def box27773_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram11_right.bind (run row27773Orientation.signs 15 0x9053a64095409053a4509540a06590534350a640954060524051a4505310))).map Grid.toRows)
private def box27773_8_gram13_run0 : Option (Grid 12) := box27773_8_gram13_run0Rows.map Grid.ofRows
private theorem box27773_8_gram13_run0_eq : (box27773_8_gram11_right.bind (run row27773Orientation.signs 15 0x9053a64095409053a4509540a06590534350a640954060524051a4505310)) = box27773_8_gram13_run0 := by decide +kernel

private theorem box27773_8_gram13_run : box27773_8_gram11_right.bind (run row27773Orientation.signs 15 0x9053a64095409053a4509540a06590534350a640954060524051a4505310) = box27773_8_gram13_run0 :=
  box27773_8_gram13_run0_eq

private def box27773_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram13_run0 0 0 1 2 (46713243316357) false).map Grid.toRows)
private def box27773_8_gram13_left : Option (Grid 12) := box27773_8_gram13_leftRows.map Grid.ofRows
private theorem box27773_8_gram13_left_eq : splitChild? row27773Orientation.signs box27773_8_gram13_run0 0 0 1 2 (46713243316357) false = box27773_8_gram13_left := by decide +kernel

private def box27773_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram13_run0 0 0 1 2 (46713243316357) true).map Grid.toRows)
private def box27773_8_gram13_right : Option (Grid 12) := box27773_8_gram13_rightRows.map Grid.ofRows
private theorem box27773_8_gram13_right_eq : splitChild? row27773Orientation.signs box27773_8_gram13_run0 0 0 1 2 (46713243316357) true = box27773_8_gram13_right := by decide +kernel

private def box27773_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram13_left.bind (run row27773Orientation.signs 32 0xa2b6b296b2a5b593a6839653925363826372b362a352863282a1a28182717621a3217321964095406340a2b686a5b26471546154905386726472607263526152605270428532753281327032a28182714251762185217521732153219540612052103210))).map Grid.toRows)
private def box27773_8_gram14_run0 : Option (Grid 12) := box27773_8_gram14_run0Rows.map Grid.ofRows
private theorem box27773_8_gram14_run0_eq : (box27773_8_gram13_left.bind (run row27773Orientation.signs 32 0xa2b6b296b2a5b593a6839653925363826372b362a352863282a1a28182717621a3217321964095406340a2b686a5b26471546154905386726472607263526152605270428532753281327032a28182714251762185217521732153219540612052103210)) = box27773_8_gram14_run0 := by decide +kernel

private def box27773_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram14_run0.bind (run row27773Orientation.signs 18 0xa2b6b296b2a5b593a6839653925363826372b362a352863282a1a28182717621a3217321))).map Grid.toRows)
private def box27773_8_gram14_run32 : Option (Grid 12) := box27773_8_gram14_run32Rows.map Grid.ofRows
private theorem box27773_8_gram14_run32_eq : (box27773_8_gram14_run0.bind (run row27773Orientation.signs 18 0xa2b6b296b2a5b593a6839653925363826372b362a352863282a1a28182717621a3217321)) = box27773_8_gram14_run32 := by decide +kernel

private theorem box27773_8_gram14_run : box27773_8_gram13_left.bind (run row27773Orientation.signs 50 0xa2b6b296b2a5b593a6839653925363826372b362a352863282a1a28182717621a3217321964095406340a2b686a5b26471546154905386726472607263526152605270428532753281327032a28182714251762185217521732153219540612052103210) = box27773_8_gram14_run32 :=
  run_from_eq row27773Orientation.signs 32 18 0xa2b6b296b2a5b593a6839653925363826372b362a352863282a1a28182717621a3217321964095406340a2b686a5b26471546154905386726472607263526152605270428532753281327032a28182714251762185217521732153219540612052103210 box27773_8_gram14_run0_eq (box27773_8_gram14_run32_eq)

def box27773_8_gram14 : Tree 12 := .close 50 0xa2b6b296b2a5b593a6839653925363826372b362a352863282a1a28182717621a3217321964095406340a2b686a5b26471546154905386726472607263526152605270428532753281327032a28182714251762185217521732153219540612052103210
private theorem box27773_8_gram14_checked : box27773_8_gram14.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box27773_8_gram14_run (by decide +kernel)

private def box27773_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram13_right.bind (run row27773Orientation.signs 13 0xa182a1528132827182a5a2657154853275328132752152103210))).map Grid.toRows)
private def box27773_8_gram15_run0 : Option (Grid 12) := box27773_8_gram15_run0Rows.map Grid.ofRows
private theorem box27773_8_gram15_run0_eq : (box27773_8_gram13_right.bind (run row27773Orientation.signs 13 0xa182a1528132827182a5a2657154853275328132752152103210)) = box27773_8_gram15_run0 := by decide +kernel

private theorem box27773_8_gram15_run : box27773_8_gram13_right.bind (run row27773Orientation.signs 13 0xa182a1528132827182a5a2657154853275328132752152103210) = box27773_8_gram15_run0 :=
  box27773_8_gram15_run0_eq

def box27773_8_gram15 : Tree 12 := .close 13 0xa182a1528132827182a5a2657154853275328132752152103210
private theorem box27773_8_gram15_checked : box27773_8_gram15.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box27773_8_gram15_run (by decide +kernel)

def box27773_8_gram13 : Tree 12 := .split 15 0x9053a64095409053a4509540a06590534350a640954060524051a4505310 1 2 (46713243316357) box27773_8_gram14 box27773_8_gram15
private theorem box27773_8_gram13_checked : box27773_8_gram13.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box27773_8_gram13_run box27773_8_gram13_left_eq box27773_8_gram13_right_eq box27773_8_gram14_checked box27773_8_gram15_checked

def box27773_8_gram11 : Tree 12 := .split 12 0xa0659053a640a065a421a0216472a2818271425153213210 0 5 (106107705682251) box27773_8_gram12 box27773_8_gram13
private theorem box27773_8_gram11_checked : box27773_8_gram11.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box27773_8_gram11_run box27773_8_gram11_left_eq box27773_8_gram11_right_eq box27773_8_gram12_checked box27773_8_gram13_checked

def box27773_8_gram9 : Tree 12 := .split 1 0x4051 1 2 (38552507010269) box27773_8_gram10 box27773_8_gram11
private theorem box27773_8_gram9_checked : box27773_8_gram9.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box27773_8_gram9_run box27773_8_gram9_left_eq box27773_8_gram9_right_eq box27773_8_gram10_checked box27773_8_gram11_checked

def box27773_8_gram7 : Tree 12 := .split 3 0x764250215210 0 5 (95381888415088) box27773_8_gram8 box27773_8_gram9
private theorem box27773_8_gram7_checked : box27773_8_gram7.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box27773_8_gram7_run box27773_8_gram7_left_eq box27773_8_gram7_right_eq box27773_8_gram8_checked box27773_8_gram9_checked

private theorem box27773_8_gram16_run : box27773_8_gram6_right.bind (run row27773Orientation.signs 0 0x0) = box27773_8_gram6_right :=
  run_from_zero row27773Orientation.signs 0 box27773_8_gram6_right

private def box27773_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram6_right 0 0 0 5 (94263702111541) false).map Grid.toRows)
private def box27773_8_gram16_left : Option (Grid 12) := box27773_8_gram16_leftRows.map Grid.ofRows
private theorem box27773_8_gram16_left_eq : splitChild? row27773Orientation.signs box27773_8_gram6_right 0 0 0 5 (94263702111541) false = box27773_8_gram16_left := by decide +kernel

private def box27773_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram6_right 0 0 0 5 (94263702111541) true).map Grid.toRows)
private def box27773_8_gram16_right : Option (Grid 12) := box27773_8_gram16_rightRows.map Grid.ofRows
private theorem box27773_8_gram16_right_eq : splitChild? row27773Orientation.signs box27773_8_gram6_right 0 0 0 5 (94263702111541) true = box27773_8_gram16_right := by decide +kernel

private def box27773_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram16_left.bind (run row27773Orientation.signs 6 0x764270324051435032505210))).map Grid.toRows)
private def box27773_8_gram17_run0 : Option (Grid 12) := box27773_8_gram17_run0Rows.map Grid.ofRows
private theorem box27773_8_gram17_run0_eq : (box27773_8_gram16_left.bind (run row27773Orientation.signs 6 0x764270324051435032505210)) = box27773_8_gram17_run0 := by decide +kernel

private theorem box27773_8_gram17_run : box27773_8_gram16_left.bind (run row27773Orientation.signs 6 0x764270324051435032505210) = box27773_8_gram17_run0 :=
  box27773_8_gram17_run0_eq

private def box27773_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram17_run0 0 0 1 2 (71195452234623) false).map Grid.toRows)
private def box27773_8_gram17_left : Option (Grid 12) := box27773_8_gram17_leftRows.map Grid.ofRows
private theorem box27773_8_gram17_left_eq : splitChild? row27773Orientation.signs box27773_8_gram17_run0 0 0 1 2 (71195452234623) false = box27773_8_gram17_left := by decide +kernel

private def box27773_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram17_run0 0 0 1 2 (71195452234623) true).map Grid.toRows)
private def box27773_8_gram17_right : Option (Grid 12) := box27773_8_gram17_rightRows.map Grid.ofRows
private theorem box27773_8_gram17_right_eq : splitChild? row27773Orientation.signs box27773_8_gram17_run0 0 0 1 2 (71195452234623) true = box27773_8_gram17_right := by decide +kernel

private def box27773_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram17_left.bind (run row27773Orientation.signs 32 0xa2b6a450a640a083a321a450a2b6a065b490a640b0649053b062a271b490a4509540a0659053b49263726072b062a621a0217021a64095406120a475b0647154a08392539053b492607275328032a781a2818271a321732170219540a265b2647154925390536472615260427532a271425142317321532152103210))).map Grid.toRows)
private def box27773_8_gram18_run0 : Option (Grid 12) := box27773_8_gram18_run0Rows.map Grid.ofRows
private theorem box27773_8_gram18_run0_eq : (box27773_8_gram17_left.bind (run row27773Orientation.signs 32 0xa2b6a450a640a083a321a450a2b6a065b490a640b0649053b062a271b490a4509540a0659053b49263726072b062a621a0217021a64095406120a475b0647154a08392539053b492607275328032a781a2818271a321732170219540a265b2647154925390536472615260427532a271425142317321532152103210)) = box27773_8_gram18_run0 := by decide +kernel

private def box27773_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram18_run0.bind (run row27773Orientation.signs 30 0xa2b6a450a640a083a321a450a2b6a065b490a640b0649053b062a271b490a4509540a0659053b49263726072b062a621a0217021a64095406120a475))).map Grid.toRows)
private def box27773_8_gram18_run32 : Option (Grid 12) := box27773_8_gram18_run32Rows.map Grid.ofRows
private theorem box27773_8_gram18_run32_eq : (box27773_8_gram18_run0.bind (run row27773Orientation.signs 30 0xa2b6a450a640a083a321a450a2b6a065b490a640b0649053b062a271b490a4509540a0659053b49263726072b062a621a0217021a64095406120a475)) = box27773_8_gram18_run32 := by decide +kernel

private theorem box27773_8_gram18_run : box27773_8_gram17_left.bind (run row27773Orientation.signs 62 0xa2b6a450a640a083a321a450a2b6a065b490a640b0649053b062a271b490a4509540a0659053b49263726072b062a621a0217021a64095406120a475b0647154a08392539053b492607275328032a781a2818271a321732170219540a265b2647154925390536472615260427532a271425142317321532152103210) = box27773_8_gram18_run32 :=
  run_from_eq row27773Orientation.signs 32 30 0xa2b6a450a640a083a321a450a2b6a065b490a640b0649053b062a271b490a4509540a0659053b49263726072b062a621a0217021a64095406120a475b0647154a08392539053b492607275328032a781a2818271a321732170219540a265b2647154925390536472615260427532a271425142317321532152103210 box27773_8_gram18_run0_eq (box27773_8_gram18_run32_eq)

private def box27773_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram18_run32 0 0 0 5 (82978791692604) false).map Grid.toRows)
private def box27773_8_gram18_left : Option (Grid 12) := box27773_8_gram18_leftRows.map Grid.ofRows
private theorem box27773_8_gram18_left_eq : splitChild? row27773Orientation.signs box27773_8_gram18_run32 0 0 0 5 (82978791692604) false = box27773_8_gram18_left := by decide +kernel

private def box27773_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram18_run32 0 0 0 5 (82978791692604) true).map Grid.toRows)
private def box27773_8_gram18_right : Option (Grid 12) := box27773_8_gram18_rightRows.map Grid.ofRows
private theorem box27773_8_gram18_right_eq : splitChild? row27773Orientation.signs box27773_8_gram18_run32 0 0 0 5 (82978791692604) true = box27773_8_gram18_right := by decide +kernel

private def box27773_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram18_left.bind (run row27773Orientation.signs 32 0xa265a6b4a283a352a2818271b490a450a2b6b2a5a065b0647154b593a08390536472b362a35263526052753240514231a3217321532143503250a64095405210))).map Grid.toRows)
private def box27773_8_gram19_run0 : Option (Grid 12) := box27773_8_gram19_run0Rows.map Grid.ofRows
private theorem box27773_8_gram19_run0_eq : (box27773_8_gram18_left.bind (run row27773Orientation.signs 32 0xa265a6b4a283a352a2818271b490a450a2b6b2a5a065b0647154b593a08390536472b362a35263526052753240514231a3217321532143503250a64095405210)) = box27773_8_gram19_run0 := by decide +kernel

private theorem box27773_8_gram19_run : box27773_8_gram18_left.bind (run row27773Orientation.signs 32 0xa265a6b4a283a352a2818271b490a450a2b6b2a5a065b0647154b593a08390536472b362a35263526052753240514231a3217321532143503250a64095405210) = box27773_8_gram19_run0 :=
  box27773_8_gram19_run0_eq

def box27773_8_gram19 : Tree 12 := .close 32 0xa265a6b4a283a352a2818271b490a450a2b6b2a5a065b0647154b593a08390536472b362a35263526052753240514231a3217321532143503250a64095405210
private theorem box27773_8_gram19_checked : box27773_8_gram19.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box27773_8_gram19_run (by decide +kernel)

private def box27773_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram18_right.bind (run row27773Orientation.signs 32 0xb276b2a5a29576b4b574b764647276327532b7a1a781a2714251a721a9b0b490a950b14063b9a2b652b6b2a596b4b064b593b1939053b043b49096509150a6409540b340b06491549053b490b064b4904350954090536472b062605240514231435095405310))).map Grid.toRows)
private def box27773_8_gram20_run0 : Option (Grid 12) := box27773_8_gram20_run0Rows.map Grid.ofRows
private theorem box27773_8_gram20_run0_eq : (box27773_8_gram18_right.bind (run row27773Orientation.signs 32 0xb276b2a5a29576b4b574b764647276327532b7a1a781a2714251a721a9b0b490a950b14063b9a2b652b6b2a596b4b064b593b1939053b043b49096509150a6409540b340b06491549053b490b064b4904350954090536472b062605240514231435095405310)) = box27773_8_gram20_run0 := by decide +kernel

private def box27773_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram20_run0.bind (run row27773Orientation.signs 19 0xb276b2a5a29576b4b574b764647276327532b7a1a781a2714251a721a9b0b490a950b14063b9))).map Grid.toRows)
private def box27773_8_gram20_run32 : Option (Grid 12) := box27773_8_gram20_run32Rows.map Grid.ofRows
private theorem box27773_8_gram20_run32_eq : (box27773_8_gram20_run0.bind (run row27773Orientation.signs 19 0xb276b2a5a29576b4b574b764647276327532b7a1a781a2714251a721a9b0b490a950b14063b9)) = box27773_8_gram20_run32 := by decide +kernel

private theorem box27773_8_gram20_run : box27773_8_gram18_right.bind (run row27773Orientation.signs 51 0xb276b2a5a29576b4b574b764647276327532b7a1a781a2714251a721a9b0b490a950b14063b9a2b652b6b2a596b4b064b593b1939053b043b49096509150a6409540b340b06491549053b490b064b4904350954090536472b062605240514231435095405310) = box27773_8_gram20_run32 :=
  run_from_eq row27773Orientation.signs 32 19 0xb276b2a5a29576b4b574b764647276327532b7a1a781a2714251a721a9b0b490a950b14063b9a2b652b6b2a596b4b064b593b1939053b043b49096509150a6409540b340b06491549053b490b064b4904350954090536472b062605240514231435095405310 box27773_8_gram20_run0_eq (box27773_8_gram20_run32_eq)

def box27773_8_gram20 : Tree 12 := .close 51 0xb276b2a5a29576b4b574b764647276327532b7a1a781a2714251a721a9b0b490a950b14063b9a2b652b6b2a596b4b064b593b1939053b043b49096509150a6409540b340b06491549053b490b064b4904350954090536472b062605240514231435095405310
private theorem box27773_8_gram20_checked : box27773_8_gram20.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box27773_8_gram20_run (by decide +kernel)

def box27773_8_gram18 : Tree 12 := .split 62 0xa2b6a450a640a083a321a450a2b6a065b490a640b0649053b062a271b490a4509540a0659053b49263726072b062a621a0217021a64095406120a475b0647154a08392539053b492607275328032a781a2818271a321732170219540a265b2647154925390536472615260427532a271425142317321532152103210 0 5 (82978791692604) box27773_8_gram19 box27773_8_gram20
private theorem box27773_8_gram18_checked : box27773_8_gram18.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box27773_8_gram18_run box27773_8_gram18_left_eq box27773_8_gram18_right_eq box27773_8_gram19_checked box27773_8_gram20_checked

private def box27773_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram17_right.bind (run row27773Orientation.signs 32 0xa0839053a621a3219540a265a065a621a265a640a083a321a265a671a271a485607276326132a78170218530843071549053637263526152605285327532803282717321532152103210))).map Grid.toRows)
private def box27773_8_gram21_run0 : Option (Grid 12) := box27773_8_gram21_run0Rows.map Grid.ofRows
private theorem box27773_8_gram21_run0_eq : (box27773_8_gram17_right.bind (run row27773Orientation.signs 32 0xa0839053a621a3219540a265a065a621a265a640a083a321a265a671a271a485607276326132a78170218530843071549053637263526152605285327532803282717321532152103210)) = box27773_8_gram21_run0 := by decide +kernel

private def box27773_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram21_run0.bind (run row27773Orientation.signs 5 0xa0839053a621a3219540))).map Grid.toRows)
private def box27773_8_gram21_run32 : Option (Grid 12) := box27773_8_gram21_run32Rows.map Grid.ofRows
private theorem box27773_8_gram21_run32_eq : (box27773_8_gram21_run0.bind (run row27773Orientation.signs 5 0xa0839053a621a3219540)) = box27773_8_gram21_run32 := by decide +kernel

private theorem box27773_8_gram21_run : box27773_8_gram17_right.bind (run row27773Orientation.signs 37 0xa0839053a621a3219540a265a065a621a265a640a083a321a265a671a271a485607276326132a78170218530843071549053637263526152605285327532803282717321532152103210) = box27773_8_gram21_run32 :=
  run_from_eq row27773Orientation.signs 32 5 0xa0839053a621a3219540a265a065a621a265a640a083a321a265a671a271a485607276326132a78170218530843071549053637263526152605285327532803282717321532152103210 box27773_8_gram21_run0_eq (box27773_8_gram21_run32_eq)

private def box27773_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram21_run32 0 0 0 5 (82978791692604) false).map Grid.toRows)
private def box27773_8_gram21_left : Option (Grid 12) := box27773_8_gram21_leftRows.map Grid.ofRows
private theorem box27773_8_gram21_left_eq : splitChild? row27773Orientation.signs box27773_8_gram21_run32 0 0 0 5 (82978791692604) false = box27773_8_gram21_left := by decide +kernel

private def box27773_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram21_run32 0 0 0 5 (82978791692604) true).map Grid.toRows)
private def box27773_8_gram21_right : Option (Grid 12) := box27773_8_gram21_rightRows.map Grid.ofRows
private theorem box27773_8_gram21_right_eq : splitChild? row27773Orientation.signs box27773_8_gram21_run32 0 0 0 5 (82978791692604) true = box27773_8_gram21_right := by decide +kernel

private def box27773_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram21_left.bind (run row27773Orientation.signs 32 0x21a8a265a16561a2a2716150a6b9a9b6a950a6509650a6409640954060a5a065a08390536072a352a7818271a321a6409540a26571547054905375324051a45053105210))).map Grid.toRows)
private def box27773_8_gram22_run0 : Option (Grid 12) := box27773_8_gram22_run0Rows.map Grid.ofRows
private theorem box27773_8_gram22_run0_eq : (box27773_8_gram21_left.bind (run row27773Orientation.signs 32 0x21a8a265a16561a2a2716150a6b9a9b6a950a6509650a6409640954060a5a065a08390536072a352a7818271a321a6409540a26571547054905375324051a45053105210)) = box27773_8_gram22_run0 := by decide +kernel

private def box27773_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram22_run0.bind (run row27773Orientation.signs 2 0x21a8a265))).map Grid.toRows)
private def box27773_8_gram22_run32 : Option (Grid 12) := box27773_8_gram22_run32Rows.map Grid.ofRows
private theorem box27773_8_gram22_run32_eq : (box27773_8_gram22_run0.bind (run row27773Orientation.signs 2 0x21a8a265)) = box27773_8_gram22_run32 := by decide +kernel

private theorem box27773_8_gram22_run : box27773_8_gram21_left.bind (run row27773Orientation.signs 34 0x21a8a265a16561a2a2716150a6b9a9b6a950a6509650a6409640954060a5a065a08390536072a352a7818271a321a6409540a26571547054905375324051a45053105210) = box27773_8_gram22_run32 :=
  run_from_eq row27773Orientation.signs 32 2 0x21a8a265a16561a2a2716150a6b9a9b6a950a6509650a6409640954060a5a065a08390536072a352a7818271a321a6409540a26571547054905375324051a45053105210 box27773_8_gram22_run0_eq (box27773_8_gram22_run32_eq)

def box27773_8_gram22 : Tree 12 := .close 34 0x21a8a265a16561a2a2716150a6b9a9b6a950a6509650a6409640954060a5a065a08390536072a352a7818271a321a6409540a26571547054905375324051a45053105210
private theorem box27773_8_gram22_checked : box27773_8_gram22.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box27773_8_gram22_run (by decide +kernel)

private def box27773_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram21_right.bind (run row27773Orientation.signs 32 0xa162a271a2616150a6b9a9b660a5a083a352a152a781a2818271a721a321a950a6509650a64096409540a265a0657154a0839053a352605260427532425140514231a4504350954053105210))).map Grid.toRows)
private def box27773_8_gram23_run0 : Option (Grid 12) := box27773_8_gram23_run0Rows.map Grid.ofRows
private theorem box27773_8_gram23_run0_eq : (box27773_8_gram21_right.bind (run row27773Orientation.signs 32 0xa162a271a2616150a6b9a9b660a5a083a352a152a781a2818271a721a321a950a6509650a64096409540a265a0657154a0839053a352605260427532425140514231a4504350954053105210)) = box27773_8_gram23_run0 := by decide +kernel

private def box27773_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram23_run0.bind (run row27773Orientation.signs 6 0xa162a271a2616150a6b9a9b6))).map Grid.toRows)
private def box27773_8_gram23_run32 : Option (Grid 12) := box27773_8_gram23_run32Rows.map Grid.ofRows
private theorem box27773_8_gram23_run32_eq : (box27773_8_gram23_run0.bind (run row27773Orientation.signs 6 0xa162a271a2616150a6b9a9b6)) = box27773_8_gram23_run32 := by decide +kernel

private theorem box27773_8_gram23_run : box27773_8_gram21_right.bind (run row27773Orientation.signs 38 0xa162a271a2616150a6b9a9b660a5a083a352a152a781a2818271a721a321a950a6509650a64096409540a265a0657154a0839053a352605260427532425140514231a4504350954053105210) = box27773_8_gram23_run32 :=
  run_from_eq row27773Orientation.signs 32 6 0xa162a271a2616150a6b9a9b660a5a083a352a152a781a2818271a721a321a950a6509650a64096409540a265a0657154a0839053a352605260427532425140514231a4504350954053105210 box27773_8_gram23_run0_eq (box27773_8_gram23_run32_eq)

def box27773_8_gram23 : Tree 12 := .close 38 0xa162a271a2616150a6b9a9b660a5a083a352a152a781a2818271a721a321a950a6509650a64096409540a265a0657154a0839053a352605260427532425140514231a4504350954053105210
private theorem box27773_8_gram23_checked : box27773_8_gram23.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box27773_8_gram23_run (by decide +kernel)

def box27773_8_gram21 : Tree 12 := .split 37 0xa0839053a621a3219540a265a065a621a265a640a083a321a265a671a271a485607276326132a78170218530843071549053637263526152605285327532803282717321532152103210 0 5 (82978791692604) box27773_8_gram22 box27773_8_gram23
private theorem box27773_8_gram21_checked : box27773_8_gram21.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box27773_8_gram21_run box27773_8_gram21_left_eq box27773_8_gram21_right_eq box27773_8_gram22_checked box27773_8_gram23_checked

def box27773_8_gram17 : Tree 12 := .split 6 0x764270324051435032505210 1 2 (71195452234623) box27773_8_gram18 box27773_8_gram21
private theorem box27773_8_gram17_checked : box27773_8_gram17.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box27773_8_gram17_run box27773_8_gram17_left_eq box27773_8_gram17_right_eq box27773_8_gram18_checked box27773_8_gram21_checked

private def box27773_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram16_right.bind (run row27773Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27773_8_gram24_run0 : Option (Grid 12) := box27773_8_gram24_run0Rows.map Grid.ofRows
private theorem box27773_8_gram24_run0_eq : (box27773_8_gram16_right.bind (run row27773Orientation.signs 1 0x4051)) = box27773_8_gram24_run0 := by decide +kernel

private theorem box27773_8_gram24_run : box27773_8_gram16_right.bind (run row27773Orientation.signs 1 0x4051) = box27773_8_gram24_run0 :=
  box27773_8_gram24_run0_eq

private def box27773_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram24_run0 0 0 1 2 (71195452234623) false).map Grid.toRows)
private def box27773_8_gram24_left : Option (Grid 12) := box27773_8_gram24_leftRows.map Grid.ofRows
private theorem box27773_8_gram24_left_eq : splitChild? row27773Orientation.signs box27773_8_gram24_run0 0 0 1 2 (71195452234623) false = box27773_8_gram24_left := by decide +kernel

private def box27773_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram24_run0 0 0 1 2 (71195452234623) true).map Grid.toRows)
private def box27773_8_gram24_right : Option (Grid 12) := box27773_8_gram24_rightRows.map Grid.ofRows
private theorem box27773_8_gram24_right_eq : splitChild? row27773Orientation.signs box27773_8_gram24_run0 0 0 1 2 (71195452234623) true = box27773_8_gram24_right := by decide +kernel

private def box27773_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram24_left.bind (run row27773Orientation.signs 20 0xa083a321a265a640a495a083a321607270219540a2659053605280327032a2818271532152103210))).map Grid.toRows)
private def box27773_8_gram25_run0 : Option (Grid 12) := box27773_8_gram25_run0Rows.map Grid.ofRows
private theorem box27773_8_gram25_run0_eq : (box27773_8_gram24_left.bind (run row27773Orientation.signs 20 0xa083a321a265a640a495a083a321607270219540a2659053605280327032a2818271532152103210)) = box27773_8_gram25_run0 := by decide +kernel

private theorem box27773_8_gram25_run : box27773_8_gram24_left.bind (run row27773Orientation.signs 20 0xa083a321a265a640a495a083a321607270219540a2659053605280327032a2818271532152103210) = box27773_8_gram25_run0 :=
  box27773_8_gram25_run0_eq

private def box27773_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram25_run0 0 0 0 5 (105548612530478) false).map Grid.toRows)
private def box27773_8_gram25_left : Option (Grid 12) := box27773_8_gram25_leftRows.map Grid.ofRows
private theorem box27773_8_gram25_left_eq : splitChild? row27773Orientation.signs box27773_8_gram25_run0 0 0 0 5 (105548612530478) false = box27773_8_gram25_left := by decide +kernel

private def box27773_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram25_run0 0 0 0 5 (105548612530478) true).map Grid.toRows)
private def box27773_8_gram25_right : Option (Grid 12) := box27773_8_gram25_rightRows.map Grid.ofRows
private theorem box27773_8_gram25_right_eq : splitChild? row27773Orientation.signs box27773_8_gram25_run0 0 0 0 5 (105548612530478) true = box27773_8_gram25_right := by decide +kernel

private def box27773_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram25_left.bind (run row27773Orientation.signs 32 0x53a2a38282a1a2818271327173a8a1657194975491549753754361a2a352753282a1a271a721a621a3217321954073a8a781a2818271a72171549053a352a1527532a2818271954073a89053a352a152a721a321732191509540a26571547532a621732143506152405153105210))).map Grid.toRows)
private def box27773_8_gram26_run0 : Option (Grid 12) := box27773_8_gram26_run0Rows.map Grid.ofRows
private theorem box27773_8_gram26_run0_eq : (box27773_8_gram25_left.bind (run row27773Orientation.signs 32 0x53a2a38282a1a2818271327173a8a1657194975491549753754361a2a352753282a1a271a721a621a3217321954073a8a781a2818271a72171549053a352a1527532a2818271954073a89053a352a152a721a321732191509540a26571547532a621732143506152405153105210)) = box27773_8_gram26_run0 := by decide +kernel

private def box27773_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram26_run0.bind (run row27773Orientation.signs 23 0x53a2a38282a1a2818271327173a8a1657194975491549753754361a2a352753282a1a271a721a621a32173219540))).map Grid.toRows)
private def box27773_8_gram26_run32 : Option (Grid 12) := box27773_8_gram26_run32Rows.map Grid.ofRows
private theorem box27773_8_gram26_run32_eq : (box27773_8_gram26_run0.bind (run row27773Orientation.signs 23 0x53a2a38282a1a2818271327173a8a1657194975491549753754361a2a352753282a1a271a721a621a32173219540)) = box27773_8_gram26_run32 := by decide +kernel

private theorem box27773_8_gram26_run : box27773_8_gram25_left.bind (run row27773Orientation.signs 55 0x53a2a38282a1a2818271327173a8a1657194975491549753754361a2a352753282a1a271a721a621a3217321954073a8a781a2818271a72171549053a352a1527532a2818271954073a89053a352a152a721a321732191509540a26571547532a621732143506152405153105210) = box27773_8_gram26_run32 :=
  run_from_eq row27773Orientation.signs 32 23 0x53a2a38282a1a2818271327173a8a1657194975491549753754361a2a352753282a1a271a721a621a3217321954073a8a781a2818271a72171549053a352a1527532a2818271954073a89053a352a152a721a321732191509540a26571547532a621732143506152405153105210 box27773_8_gram26_run0_eq (box27773_8_gram26_run32_eq)

def box27773_8_gram26 : Tree 12 := .close 55 0x53a2a38282a1a2818271327173a8a1657194975491549753754361a2a352753282a1a271a721a621a3217321954073a8a781a2818271a72171549053a352a1527532a2818271954073a89053a352a152a721a321732191509540a26571547532a621732143506152405153105210
private theorem box27773_8_gram26_checked : box27773_8_gram26.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box27773_8_gram26_run (by decide +kernel)

private def box27773_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram25_right.bind (run row27773Orientation.signs 22 0xa182a17282a1a781a281827171547543a152753273a8a352a721a3214350a2654051a6216150a64053105210))).map Grid.toRows)
private def box27773_8_gram27_run0 : Option (Grid 12) := box27773_8_gram27_run0Rows.map Grid.ofRows
private theorem box27773_8_gram27_run0_eq : (box27773_8_gram25_right.bind (run row27773Orientation.signs 22 0xa182a17282a1a781a281827171547543a152753273a8a352a721a3214350a2654051a6216150a64053105210)) = box27773_8_gram27_run0 := by decide +kernel

private theorem box27773_8_gram27_run : box27773_8_gram25_right.bind (run row27773Orientation.signs 22 0xa182a17282a1a781a281827171547543a152753273a8a352a721a3214350a2654051a6216150a64053105210) = box27773_8_gram27_run0 :=
  box27773_8_gram27_run0_eq

def box27773_8_gram27 : Tree 12 := .close 22 0xa182a17282a1a781a281827171547543a152753273a8a352a721a3214350a2654051a6216150a64053105210
private theorem box27773_8_gram27_checked : box27773_8_gram27.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box27773_8_gram27_run (by decide +kernel)

def box27773_8_gram25 : Tree 12 := .split 20 0xa083a321a265a640a495a083a321607270219540a2659053605280327032a2818271532152103210 0 5 (105548612530478) box27773_8_gram26 box27773_8_gram27
private theorem box27773_8_gram25_checked : box27773_8_gram25.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box27773_8_gram25_run box27773_8_gram25_left_eq box27773_8_gram25_right_eq box27773_8_gram26_checked box27773_8_gram27_checked

private def box27773_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram24_right.bind (run row27773Orientation.signs 16 0xa6218132803282a1a281813282a1a321a265a621a2656152a281823152103210))).map Grid.toRows)
private def box27773_8_gram28_run0 : Option (Grid 12) := box27773_8_gram28_run0Rows.map Grid.ofRows
private theorem box27773_8_gram28_run0_eq : (box27773_8_gram24_right.bind (run row27773Orientation.signs 16 0xa6218132803282a1a281813282a1a321a265a621a2656152a281823152103210)) = box27773_8_gram28_run0 := by decide +kernel

private theorem box27773_8_gram28_run : box27773_8_gram24_right.bind (run row27773Orientation.signs 16 0xa6218132803282a1a281813282a1a321a265a621a2656152a281823152103210) = box27773_8_gram28_run0 :=
  box27773_8_gram28_run0_eq

private def box27773_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram28_run0 0 0 0 5 (105548612530478) false).map Grid.toRows)
private def box27773_8_gram28_left : Option (Grid 12) := box27773_8_gram28_leftRows.map Grid.ofRows
private theorem box27773_8_gram28_left_eq : splitChild? row27773Orientation.signs box27773_8_gram28_run0 0 0 0 5 (105548612530478) false = box27773_8_gram28_left := by decide +kernel

private def box27773_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram28_run0 0 0 0 5 (105548612530478) true).map Grid.toRows)
private def box27773_8_gram28_right : Option (Grid 12) := box27773_8_gram28_rightRows.map Grid.ofRows
private theorem box27773_8_gram28_right_eq : splitChild? row27773Orientation.signs box27773_8_gram28_run0 0 0 0 5 (105548612530478) true = box27773_8_gram28_right := by decide +kernel

private def box27773_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram28_left.bind (run row27773Orientation.signs 32 0x50b6b586b8a586a5b0a560a5b065b593b043b3a2b342a2818621b490a1509540b296b064a08392539053b062a3528532813282a1a321b4a09650a4506450435061509640954086a560a5a265a065b264a0839053a3526052405142509540853053105210))).map Grid.toRows)
private def box27773_8_gram29_run0 : Option (Grid 12) := box27773_8_gram29_run0Rows.map Grid.ofRows
private theorem box27773_8_gram29_run0_eq : (box27773_8_gram28_left.bind (run row27773Orientation.signs 32 0x50b6b586b8a586a5b0a560a5b065b593b043b3a2b342a2818621b490a1509540b296b064a08392539053b062a3528532813282a1a321b4a09650a4506450435061509640954086a560a5a265a065b264a0839053a3526052405142509540853053105210)) = box27773_8_gram29_run0 := by decide +kernel

private def box27773_8_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram29_run0.bind (run row27773Orientation.signs 18 0x50b6b586b8a586a5b0a560a5b065b593b043b3a2b342a2818621b490a1509540b296b064))).map Grid.toRows)
private def box27773_8_gram29_run32 : Option (Grid 12) := box27773_8_gram29_run32Rows.map Grid.ofRows
private theorem box27773_8_gram29_run32_eq : (box27773_8_gram29_run0.bind (run row27773Orientation.signs 18 0x50b6b586b8a586a5b0a560a5b065b593b043b3a2b342a2818621b490a1509540b296b064)) = box27773_8_gram29_run32 := by decide +kernel

private theorem box27773_8_gram29_run : box27773_8_gram28_left.bind (run row27773Orientation.signs 50 0x50b6b586b8a586a5b0a560a5b065b593b043b3a2b342a2818621b490a1509540b296b064a08392539053b062a3528532813282a1a321b4a09650a4506450435061509640954086a560a5a265a065b264a0839053a3526052405142509540853053105210) = box27773_8_gram29_run32 :=
  run_from_eq row27773Orientation.signs 32 18 0x50b6b586b8a586a5b0a560a5b065b593b043b3a2b342a2818621b490a1509540b296b064a08392539053b062a3528532813282a1a321b4a09650a4506450435061509640954086a560a5a265a065b264a0839053a3526052405142509540853053105210 box27773_8_gram29_run0_eq (box27773_8_gram29_run32_eq)

def box27773_8_gram29 : Tree 12 := .close 50 0x50b6b586b8a586a5b0a560a5b065b593b043b3a2b342a2818621b490a1509540b296b064a08392539053b062a3528532813282a1a321b4a09650a4506450435061509640954086a560a5a265a065b264a0839053a3526052405142509540853053105210
private theorem box27773_8_gram29_checked : box27773_8_gram29.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box27773_8_gram29_run (by decide +kernel)

private def box27773_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram28_right.bind (run row27773Orientation.signs 32 0xa650a6b9a098a9b6a06598539053853282a1a621a98096506150954096baa6b96098a9b6a065985390538132803282a1a2818621a980965096409540609886a5a08398539053984285328132803282a18461a621862196509640954086a5a265a06592539053615260526042425140519540853053105210))).map Grid.toRows)
private def box27773_8_gram30_run0 : Option (Grid 12) := box27773_8_gram30_run0Rows.map Grid.ofRows
private theorem box27773_8_gram30_run0_eq : (box27773_8_gram28_right.bind (run row27773Orientation.signs 32 0xa650a6b9a098a9b6a06598539053853282a1a621a98096506150954096baa6b96098a9b6a065985390538132803282a1a2818621a980965096409540609886a5a08398539053984285328132803282a18461a621862196509640954086a5a265a06592539053615260526042425140519540853053105210)) = box27773_8_gram30_run0 := by decide +kernel

private def box27773_8_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram30_run0.bind (run row27773Orientation.signs 28 0xa650a6b9a098a9b6a06598539053853282a1a621a98096506150954096baa6b96098a9b6a065985390538132803282a1a2818621a9809650))).map Grid.toRows)
private def box27773_8_gram30_run32 : Option (Grid 12) := box27773_8_gram30_run32Rows.map Grid.ofRows
private theorem box27773_8_gram30_run32_eq : (box27773_8_gram30_run0.bind (run row27773Orientation.signs 28 0xa650a6b9a098a9b6a06598539053853282a1a621a98096506150954096baa6b96098a9b6a065985390538132803282a1a2818621a9809650)) = box27773_8_gram30_run32 := by decide +kernel

private theorem box27773_8_gram30_run : box27773_8_gram28_right.bind (run row27773Orientation.signs 60 0xa650a6b9a098a9b6a06598539053853282a1a621a98096506150954096baa6b96098a9b6a065985390538132803282a1a2818621a980965096409540609886a5a08398539053984285328132803282a18461a621862196509640954086a5a265a06592539053615260526042425140519540853053105210) = box27773_8_gram30_run32 :=
  run_from_eq row27773Orientation.signs 32 28 0xa650a6b9a098a9b6a06598539053853282a1a621a98096506150954096baa6b96098a9b6a065985390538132803282a1a2818621a980965096409540609886a5a08398539053984285328132803282a18461a621862196509640954086a5a265a06592539053615260526042425140519540853053105210 box27773_8_gram30_run0_eq (box27773_8_gram30_run32_eq)

def box27773_8_gram30 : Tree 12 := .close 60 0xa650a6b9a098a9b6a06598539053853282a1a621a98096506150954096baa6b96098a9b6a065985390538132803282a1a2818621a980965096409540609886a5a08398539053984285328132803282a18461a621862196509640954086a5a265a06592539053615260526042425140519540853053105210
private theorem box27773_8_gram30_checked : box27773_8_gram30.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box27773_8_gram30_run (by decide +kernel)

def box27773_8_gram28 : Tree 12 := .split 16 0xa6218132803282a1a281813282a1a321a265a621a2656152a281823152103210 0 5 (105548612530478) box27773_8_gram29 box27773_8_gram30
private theorem box27773_8_gram28_checked : box27773_8_gram28.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box27773_8_gram28_run box27773_8_gram28_left_eq box27773_8_gram28_right_eq box27773_8_gram29_checked box27773_8_gram30_checked

def box27773_8_gram24 : Tree 12 := .split 1 0x4051 1 2 (71195452234623) box27773_8_gram25 box27773_8_gram28
private theorem box27773_8_gram24_checked : box27773_8_gram24.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box27773_8_gram24_run box27773_8_gram24_left_eq box27773_8_gram24_right_eq box27773_8_gram25_checked box27773_8_gram28_checked

def box27773_8_gram16 : Tree 12 := .split 0 0x0 0 5 (94263702111541) box27773_8_gram17 box27773_8_gram24
private theorem box27773_8_gram16_checked : box27773_8_gram16.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box27773_8_gram16_run box27773_8_gram16_left_eq box27773_8_gram16_right_eq box27773_8_gram17_checked box27773_8_gram24_checked

def box27773_8_gram6 : Tree 12 := .split 0 0x0 1 2 (54873979622446) box27773_8_gram7 box27773_8_gram16
theorem box27773_8_gram6_checked : box27773_8_gram6.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27773_8_gram6_run box27773_8_gram6_left_eq box27773_8_gram6_right_eq box27773_8_gram7_checked box27773_8_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
