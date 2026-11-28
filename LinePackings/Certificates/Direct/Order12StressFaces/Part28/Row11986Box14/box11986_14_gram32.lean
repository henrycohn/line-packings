module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box14.Bounds

/-! # Gram checks for row 11986 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11986_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_14_gram31_left.bind (run row11986Orientation.signs 7 0x9041a37591a440a1a780a130a310))).map Grid.toRows)
private def box11986_14_gram32_run0 : Option (Grid 12) := box11986_14_gram32_run0Rows.map Grid.ofRows
private theorem box11986_14_gram32_run0_eq : (box11986_14_gram31_left.bind (run row11986Orientation.signs 7 0x9041a37591a440a1a780a130a310)) = box11986_14_gram32_run0 := by decide +kernel

private theorem box11986_14_gram32_run : box11986_14_gram31_left.bind (run row11986Orientation.signs 7 0x9041a37591a440a1a780a130a310) = box11986_14_gram32_run0 :=
  box11986_14_gram32_run0_eq

private def box11986_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_14_gram32_run0 0 0 0 5 (133861382835939) false).map Grid.toRows)
private def box11986_14_gram32_left : Option (Grid 12) := box11986_14_gram32_leftRows.map Grid.ofRows
private theorem box11986_14_gram32_left_eq : splitChild? row11986Orientation.signs box11986_14_gram32_run0 0 0 0 5 (133861382835939) false = box11986_14_gram32_left := by decide +kernel

private def box11986_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_14_gram32_run0 0 0 0 5 (133861382835939) true).map Grid.toRows)
private def box11986_14_gram32_right : Option (Grid 12) := box11986_14_gram32_rightRows.map Grid.ofRows
private theorem box11986_14_gram32_right_eq : splitChild? row11986Orientation.signs box11986_14_gram32_run0 0 0 0 5 (133861382835939) true = box11986_14_gram32_right := by decide +kernel

private def box11986_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_14_gram32_left.bind (run row11986Orientation.signs 11 0x9071917221707285825382a5a875a75332a0a350a250))).map Grid.toRows)
private def box11986_14_gram33_run0 : Option (Grid 12) := box11986_14_gram33_run0Rows.map Grid.ofRows
private theorem box11986_14_gram33_run0_eq : (box11986_14_gram32_left.bind (run row11986Orientation.signs 11 0x9071917221707285825382a5a875a75332a0a350a250)) = box11986_14_gram33_run0 := by decide +kernel

private theorem box11986_14_gram33_run : box11986_14_gram32_left.bind (run row11986Orientation.signs 11 0x9071917221707285825382a5a875a75332a0a350a250) = box11986_14_gram33_run0 :=
  box11986_14_gram33_run0_eq

private def box11986_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_14_gram33_run0 0 0 0 10 (85122204640395) false).map Grid.toRows)
private def box11986_14_gram33_left : Option (Grid 12) := box11986_14_gram33_leftRows.map Grid.ofRows
private theorem box11986_14_gram33_left_eq : splitChild? row11986Orientation.signs box11986_14_gram33_run0 0 0 0 10 (85122204640395) false = box11986_14_gram33_left := by decide +kernel

private def box11986_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_14_gram33_run0 0 0 0 10 (85122204640395) true).map Grid.toRows)
private def box11986_14_gram33_right : Option (Grid 12) := box11986_14_gram33_rightRows.map Grid.ofRows
private theorem box11986_14_gram33_right_eq : splitChild? row11986Orientation.signs box11986_14_gram33_run0 0 0 0 10 (85122204640395) true = box11986_14_gram33_right := by decide +kernel

private def box11986_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_14_gram33_left.bind (run row11986Orientation.signs 12 0x9071728591a480a3825340a132a051a0a980a350a250a130))).map Grid.toRows)
private def box11986_14_gram34_run0 : Option (Grid 12) := box11986_14_gram34_run0Rows.map Grid.ofRows
private theorem box11986_14_gram34_run0_eq : (box11986_14_gram33_left.bind (run row11986Orientation.signs 12 0x9071728591a480a3825340a132a051a0a980a350a250a130)) = box11986_14_gram34_run0 := by decide +kernel

private theorem box11986_14_gram34_run : box11986_14_gram33_left.bind (run row11986Orientation.signs 12 0x9071728591a480a3825340a132a051a0a980a350a250a130) = box11986_14_gram34_run0 :=
  box11986_14_gram34_run0_eq

private def box11986_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_14_gram34_run0 0 0 0 5 (118253603185251) false).map Grid.toRows)
private def box11986_14_gram34_left : Option (Grid 12) := box11986_14_gram34_leftRows.map Grid.ofRows
private theorem box11986_14_gram34_left_eq : splitChild? row11986Orientation.signs box11986_14_gram34_run0 0 0 0 5 (118253603185251) false = box11986_14_gram34_left := by decide +kernel

private def box11986_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_14_gram34_run0 0 0 0 5 (118253603185251) true).map Grid.toRows)
private def box11986_14_gram34_right : Option (Grid 12) := box11986_14_gram34_rightRows.map Grid.ofRows
private theorem box11986_14_gram34_right_eq : splitChild? row11986Orientation.signs box11986_14_gram34_run0 0 0 0 5 (118253603185251) true = box11986_14_gram34_right := by decide +kernel

private def box11986_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_14_gram34_left.bind (run row11986Orientation.signs 32 0x5042425140515041542154a05120429840982197518792b691a4a1948194917290729271b980a980978092b6918490847183907292718490b980b270817021709184908471837053907290529271405184a054a095a8b0a870a57285a875a7538253815371538053405154a09580a350325021505130))).map Grid.toRows)
private def box11986_14_gram35_run0 : Option (Grid 12) := box11986_14_gram35_run0Rows.map Grid.ofRows
private theorem box11986_14_gram35_run0_eq : (box11986_14_gram34_left.bind (run row11986Orientation.signs 32 0x5042425140515041542154a05120429840982197518792b691a4a1948194917290729271b980a980978092b6918490847183907292718490b980b270817021709184908471837053907290529271405184a054a095a8b0a870a57285a875a7538253815371538053405154a09580a350325021505130)) = box11986_14_gram35_run0 := by decide +kernel

private def box11986_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_14_gram35_run0.bind (run row11986Orientation.signs 27 0x5042425140515041542154a05120429840982197518792b691a4a1948194917290729271b980a980978092b691849084718390729271))).map Grid.toRows)
private def box11986_14_gram35_run32 : Option (Grid 12) := box11986_14_gram35_run32Rows.map Grid.ofRows
private theorem box11986_14_gram35_run32_eq : (box11986_14_gram35_run0.bind (run row11986Orientation.signs 27 0x5042425140515041542154a05120429840982197518792b691a4a1948194917290729271b980a980978092b691849084718390729271)) = box11986_14_gram35_run32 := by decide +kernel

private theorem box11986_14_gram35_run : box11986_14_gram34_left.bind (run row11986Orientation.signs 59 0x5042425140515041542154a05120429840982197518792b691a4a1948194917290729271b980a980978092b6918490847183907292718490b980b270817021709184908471837053907290529271405184a054a095a8b0a870a57285a875a7538253815371538053405154a09580a350325021505130) = box11986_14_gram35_run32 :=
  run_from_eq row11986Orientation.signs 32 27 0x5042425140515041542154a05120429840982197518792b691a4a1948194917290729271b980a980978092b6918490847183907292718490b980b270817021709184908471837053907290529271405184a054a095a8b0a870a57285a875a7538253815371538053405154a09580a350325021505130 box11986_14_gram35_run0_eq (box11986_14_gram35_run32_eq)

def box11986_14_gram35 : Tree 12 := .close 59 0x5042425140515041542154a05120429840982197518792b691a4a1948194917290729271b980a980978092b6918490847183907292718490b980b270817021709184908471837053907290529271405184a054a095a8b0a870a57285a875a7538253815371538053405154a09580a350325021505130
private theorem box11986_14_gram35_checked : box11986_14_gram35.checkToFrom row11986Orientation.signs (fun _ => false) box11986_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box11986_14_gram35_run (by decide +kernel)

private def box11986_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_14_gram34_right.bind (run row11986Orientation.signs 27 0x219792b691a4b980a980b870b2702170a130b0a8b8a780a570a5a8757183a7538153a053705390729052927151a09580a35021505130))).map Grid.toRows)
private def box11986_14_gram36_run0 : Option (Grid 12) := box11986_14_gram36_run0Rows.map Grid.ofRows
private theorem box11986_14_gram36_run0_eq : (box11986_14_gram34_right.bind (run row11986Orientation.signs 27 0x219792b691a4b980a980b870b2702170a130b0a8b8a780a570a5a8757183a7538153a053705390729052927151a09580a35021505130)) = box11986_14_gram36_run0 := by decide +kernel

private theorem box11986_14_gram36_run : box11986_14_gram34_right.bind (run row11986Orientation.signs 27 0x219792b691a4b980a980b870b2702170a130b0a8b8a780a570a5a8757183a7538153a053705390729052927151a09580a35021505130) = box11986_14_gram36_run0 :=
  box11986_14_gram36_run0_eq

def box11986_14_gram36 : Tree 12 := .close 27 0x219792b691a4b980a980b870b2702170a130b0a8b8a780a570a5a8757183a7538153a053705390729052927151a09580a35021505130
private theorem box11986_14_gram36_checked : box11986_14_gram36.checkToFrom row11986Orientation.signs (fun _ => false) box11986_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box11986_14_gram36_run (by decide +kernel)

def box11986_14_gram34 : Tree 12 := .split 12 0x9071728591a480a3825340a132a051a0a980a350a250a130 0 5 (118253603185251) box11986_14_gram35 box11986_14_gram36
private theorem box11986_14_gram34_checked : box11986_14_gram34.checkToFrom row11986Orientation.signs (fun _ => false) box11986_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box11986_14_gram34_run box11986_14_gram34_left_eq box11986_14_gram34_right_eq box11986_14_gram35_checked box11986_14_gram36_checked

private def box11986_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_14_gram33_right.bind (run row11986Orientation.signs 10 0x32a0a9809071431091a451a4a25340a1a980a130))).map Grid.toRows)
private def box11986_14_gram37_run0 : Option (Grid 12) := box11986_14_gram37_run0Rows.map Grid.ofRows
private theorem box11986_14_gram37_run0_eq : (box11986_14_gram33_right.bind (run row11986Orientation.signs 10 0x32a0a9809071431091a451a4a25340a1a980a130)) = box11986_14_gram37_run0 := by decide +kernel

private theorem box11986_14_gram37_run : box11986_14_gram33_right.bind (run row11986Orientation.signs 10 0x32a0a9809071431091a451a4a25340a1a980a130) = box11986_14_gram37_run0 :=
  box11986_14_gram37_run0_eq

private def box11986_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_14_gram37_run0 0 0 0 5 (118253603185251) false).map Grid.toRows)
private def box11986_14_gram37_left : Option (Grid 12) := box11986_14_gram37_leftRows.map Grid.ofRows
private theorem box11986_14_gram37_left_eq : splitChild? row11986Orientation.signs box11986_14_gram37_run0 0 0 0 5 (118253603185251) false = box11986_14_gram37_left := by decide +kernel

private def box11986_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_14_gram37_run0 0 0 0 5 (118253603185251) true).map Grid.toRows)
private def box11986_14_gram37_right : Option (Grid 12) := box11986_14_gram37_rightRows.map Grid.ofRows
private theorem box11986_14_gram37_right_eq : splitChild? row11986Orientation.signs box11986_14_gram37_run0 0 0 0 5 (118253603185251) true = box11986_14_gram37_right := by decide +kernel

private def box11986_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_14_gram37_left.bind (run row11986Orientation.signs 32 0x82a992b682a5a875a7b2b980b870b270a940b0a8b2969084b0729072b9629271405154a08490b9809780b870b270b0a892b6b296918490849172b0729072b96292718490b9809780b870b270b0a8b29691849084718390729271405184a054a08490b980b87081702170b0a88053705391729072805292719071405154a070a57285a87591a47183a753825381539172405154a0a350a2503250a15021505130))).map Grid.toRows)
private def box11986_14_gram38_run0 : Option (Grid 12) := box11986_14_gram38_run0Rows.map Grid.ofRows
private theorem box11986_14_gram38_run0_eq : (box11986_14_gram37_left.bind (run row11986Orientation.signs 32 0x82a992b682a5a875a7b2b980b870b270a940b0a8b2969084b0729072b9629271405154a08490b9809780b870b270b0a892b6b296918490849172b0729072b96292718490b9809780b870b270b0a8b29691849084718390729271405184a054a08490b980b87081702170b0a88053705391729072805292719071405154a070a57285a87591a47183a753825381539172405154a0a350a2503250a15021505130)) = box11986_14_gram38_run0 := by decide +kernel

private def box11986_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_14_gram38_run0.bind (run row11986Orientation.signs 32 0x82a992b682a5a875a7b2b980b870b270a940b0a8b2969084b0729072b9629271405154a08490b9809780b870b270b0a892b6b296918490849172b0729072b96292718490b9809780b870b270b0a8b29691849084718390729271405184a054a0))).map Grid.toRows)
private def box11986_14_gram38_run32 : Option (Grid 12) := box11986_14_gram38_run32Rows.map Grid.ofRows
private theorem box11986_14_gram38_run32_eq : (box11986_14_gram38_run0.bind (run row11986Orientation.signs 32 0x82a992b682a5a875a7b2b980b870b270a940b0a8b2969084b0729072b9629271405154a08490b9809780b870b270b0a892b6b296918490849172b0729072b96292718490b9809780b870b270b0a8b29691849084718390729271405184a054a0)) = box11986_14_gram38_run32 := by decide +kernel

private def box11986_14_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_14_gram38_run32.bind (run row11986Orientation.signs 16 0x82a992b682a5a875a7b2b980b870b270a940b0a8b2969084b0729072b9629271))).map Grid.toRows)
private def box11986_14_gram38_run64 : Option (Grid 12) := box11986_14_gram38_run64Rows.map Grid.ofRows
private theorem box11986_14_gram38_run64_eq : (box11986_14_gram38_run32.bind (run row11986Orientation.signs 16 0x82a992b682a5a875a7b2b980b870b270a940b0a8b2969084b0729072b9629271)) = box11986_14_gram38_run64 := by decide +kernel

private theorem box11986_14_gram38_run : box11986_14_gram37_left.bind (run row11986Orientation.signs 80 0x82a992b682a5a875a7b2b980b870b270a940b0a8b2969084b0729072b9629271405154a08490b9809780b870b270b0a892b6b296918490849172b0729072b96292718490b9809780b870b270b0a8b29691849084718390729271405184a054a08490b980b87081702170b0a88053705391729072805292719071405154a070a57285a87591a47183a753825381539172405154a0a350a2503250a15021505130) = box11986_14_gram38_run64 :=
  run_from_eq row11986Orientation.signs 32 48 0x82a992b682a5a875a7b2b980b870b270a940b0a8b2969084b0729072b9629271405154a08490b9809780b870b270b0a892b6b296918490849172b0729072b96292718490b9809780b870b270b0a8b29691849084718390729271405184a054a08490b980b87081702170b0a88053705391729072805292719071405154a070a57285a87591a47183a753825381539172405154a0a350a2503250a15021505130 box11986_14_gram38_run0_eq (run_from_eq row11986Orientation.signs 32 16 0x82a992b682a5a875a7b2b980b870b270a940b0a8b2969084b0729072b9629271405154a08490b9809780b870b270b0a892b6b296918490849172b0729072b96292718490b9809780b870b270b0a8b29691849084718390729271405184a054a0 box11986_14_gram38_run32_eq (box11986_14_gram38_run64_eq))

def box11986_14_gram38 : Tree 12 := .close 80 0x82a992b682a5a875a7b2b980b870b270a940b0a8b2969084b0729072b9629271405154a08490b9809780b870b270b0a892b6b296918490849172b0729072b96292718490b9809780b870b270b0a8b29691849084718390729271405184a054a08490b980b87081702170b0a88053705391729072805292719071405154a070a57285a87591a47183a753825381539172405154a0a350a2503250a15021505130
private theorem box11986_14_gram38_checked : box11986_14_gram38.checkToFrom row11986Orientation.signs (fun _ => false) box11986_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box11986_14_gram38_run (by decide +kernel)

private def box11986_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_14_gram37_right.bind (run row11986Orientation.signs 32 0x72baa2b7b296a7b29271b980b870b27092b6b29691749172b0729072b970b27074ba92b6b296b072b962b970b47092b6b2969072b962927190714071b970b270217074bab276728574539172907292719071b451b1702170b1a8b0a8b5a782a580a570a57285a87574837183a75384538253815370539172435154a032a051a0a350a25021505130))).map Grid.toRows)
private def box11986_14_gram39_run0 : Option (Grid 12) := box11986_14_gram39_run0Rows.map Grid.ofRows
private theorem box11986_14_gram39_run0_eq : (box11986_14_gram37_right.bind (run row11986Orientation.signs 32 0x72baa2b7b296a7b29271b980b870b27092b6b29691749172b0729072b970b27074ba92b6b296b072b962b970b47092b6b2969072b962927190714071b970b270217074bab276728574539172907292719071b451b1702170b1a8b0a8b5a782a580a570a57285a87574837183a75384538253815370539172435154a032a051a0a350a25021505130)) = box11986_14_gram39_run0 := by decide +kernel

private def box11986_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_14_gram39_run0.bind (run row11986Orientation.signs 32 0x72baa2b7b296a7b29271b980b870b27092b6b29691749172b0729072b970b27074ba92b6b296b072b962b970b47092b6b2969072b962927190714071b970b270217074bab2767285))).map Grid.toRows)
private def box11986_14_gram39_run32 : Option (Grid 12) := box11986_14_gram39_run32Rows.map Grid.ofRows
private theorem box11986_14_gram39_run32_eq : (box11986_14_gram39_run0.bind (run row11986Orientation.signs 32 0x72baa2b7b296a7b29271b980b870b27092b6b29691749172b0729072b970b27074ba92b6b296b072b962b970b47092b6b2969072b962927190714071b970b270217074bab2767285)) = box11986_14_gram39_run32 := by decide +kernel

private def box11986_14_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_14_gram39_run32.bind (run row11986Orientation.signs 4 0x72baa2b7b296a7b2))).map Grid.toRows)
private def box11986_14_gram39_run64 : Option (Grid 12) := box11986_14_gram39_run64Rows.map Grid.ofRows
private theorem box11986_14_gram39_run64_eq : (box11986_14_gram39_run32.bind (run row11986Orientation.signs 4 0x72baa2b7b296a7b2)) = box11986_14_gram39_run64 := by decide +kernel

private theorem box11986_14_gram39_run : box11986_14_gram37_right.bind (run row11986Orientation.signs 68 0x72baa2b7b296a7b29271b980b870b27092b6b29691749172b0729072b970b27074ba92b6b296b072b962b970b47092b6b2969072b962927190714071b970b270217074bab276728574539172907292719071b451b1702170b1a8b0a8b5a782a580a570a57285a87574837183a75384538253815370539172435154a032a051a0a350a25021505130) = box11986_14_gram39_run64 :=
  run_from_eq row11986Orientation.signs 32 36 0x72baa2b7b296a7b29271b980b870b27092b6b29691749172b0729072b970b27074ba92b6b296b072b962b970b47092b6b2969072b962927190714071b970b270217074bab276728574539172907292719071b451b1702170b1a8b0a8b5a782a580a570a57285a87574837183a75384538253815370539172435154a032a051a0a350a25021505130 box11986_14_gram39_run0_eq (run_from_eq row11986Orientation.signs 32 4 0x72baa2b7b296a7b29271b980b870b27092b6b29691749172b0729072b970b27074ba92b6b296b072b962b970b47092b6b2969072b962927190714071b970b270217074bab2767285 box11986_14_gram39_run32_eq (box11986_14_gram39_run64_eq))

def box11986_14_gram39 : Tree 12 := .close 68 0x72baa2b7b296a7b29271b980b870b27092b6b29691749172b0729072b970b27074ba92b6b296b072b962b970b47092b6b2969072b962927190714071b970b270217074bab276728574539172907292719071b451b1702170b1a8b0a8b5a782a580a570a57285a87574837183a75384538253815370539172435154a032a051a0a350a25021505130
private theorem box11986_14_gram39_checked : box11986_14_gram39.checkToFrom row11986Orientation.signs (fun _ => false) box11986_14_gram37_right = true :=
  Tree.checkToFrom_close_eq box11986_14_gram39_run (by decide +kernel)

def box11986_14_gram37 : Tree 12 := .split 10 0x32a0a9809071431091a451a4a25340a1a980a130 0 5 (118253603185251) box11986_14_gram38 box11986_14_gram39
private theorem box11986_14_gram37_checked : box11986_14_gram37.checkToFrom row11986Orientation.signs (fun _ => false) box11986_14_gram33_right = true :=
  Tree.checkToFrom_split_eq box11986_14_gram37_run box11986_14_gram37_left_eq box11986_14_gram37_right_eq box11986_14_gram38_checked box11986_14_gram39_checked

def box11986_14_gram33 : Tree 12 := .split 11 0x9071917221707285825382a5a875a75332a0a350a250 0 10 (85122204640395) box11986_14_gram34 box11986_14_gram37
private theorem box11986_14_gram33_checked : box11986_14_gram33.checkToFrom row11986Orientation.signs (fun _ => false) box11986_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box11986_14_gram33_run box11986_14_gram33_left_eq box11986_14_gram33_right_eq box11986_14_gram34_checked box11986_14_gram37_checked

private def box11986_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_14_gram32_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_14_gram40_run0 : Option (Grid 12) := box11986_14_gram40_run0Rows.map Grid.ofRows
private theorem box11986_14_gram40_run0_eq : (box11986_14_gram32_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_14_gram40_run0 := by decide +kernel

private theorem box11986_14_gram40_run : box11986_14_gram32_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_14_gram40_run0 :=
  box11986_14_gram40_run0_eq

def box11986_14_gram40 : Tree 12 := .close 1 0x5130
private theorem box11986_14_gram40_checked : box11986_14_gram40.checkToFrom row11986Orientation.signs (fun _ => false) box11986_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box11986_14_gram40_run (by decide +kernel)

def box11986_14_gram32 : Tree 12 := .split 7 0x9041a37591a440a1a780a130a310 0 5 (133861382835939) box11986_14_gram33 box11986_14_gram40
theorem box11986_14_gram32_checked : box11986_14_gram32.checkToFrom row11986Orientation.signs (fun _ => false) box11986_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box11986_14_gram32_run box11986_14_gram32_left_eq box11986_14_gram32_right_eq box11986_14_gram33_checked box11986_14_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
