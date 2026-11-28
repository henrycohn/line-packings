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
private def box27686_15_gram1259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1215_right.bind (run row27686Orientation.signs 2 0xa0727031))).map Grid.toRows)
private def box27686_15_gram1259_run0 : Option (Grid 12) := box27686_15_gram1259_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1259_run0_eq : (box27686_15_gram1215_right.bind (run row27686Orientation.signs 2 0xa0727031)) = box27686_15_gram1259_run0 := by decide +kernel

private theorem box27686_15_gram1259_run : box27686_15_gram1215_right.bind (run row27686Orientation.signs 2 0xa0727031) = box27686_15_gram1259_run0 :=
  box27686_15_gram1259_run0_eq

private def box27686_15_gram1259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1259_run0 0 0 1 10 (137347822306155) false).map Grid.toRows)
private def box27686_15_gram1259_left : Option (Grid 12) := box27686_15_gram1259_leftRows.map Grid.ofRows
private theorem box27686_15_gram1259_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1259_run0 0 0 1 10 (137347822306155) false = box27686_15_gram1259_left := by decide +kernel

private def box27686_15_gram1259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1259_run0 0 0 1 10 (137347822306155) true).map Grid.toRows)
private def box27686_15_gram1259_right : Option (Grid 12) := box27686_15_gram1259_rightRows.map Grid.ofRows
private theorem box27686_15_gram1259_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1259_run0 0 0 1 10 (137347822306155) true = box27686_15_gram1259_right := by decide +kernel

private def box27686_15_gram1260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1259_left.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_15_gram1260_run0 : Option (Grid 12) := box27686_15_gram1260_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1260_run0_eq : (box27686_15_gram1259_left.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_15_gram1260_run0 := by decide +kernel

private theorem box27686_15_gram1260_run : box27686_15_gram1259_left.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_15_gram1260_run0 :=
  box27686_15_gram1260_run0_eq

private def box27686_15_gram1260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1260_run0 0 0 3 7 (75275052380290) false).map Grid.toRows)
private def box27686_15_gram1260_left : Option (Grid 12) := box27686_15_gram1260_leftRows.map Grid.ofRows
private theorem box27686_15_gram1260_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1260_run0 0 0 3 7 (75275052380290) false = box27686_15_gram1260_left := by decide +kernel

private def box27686_15_gram1260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1260_run0 0 0 3 7 (75275052380290) true).map Grid.toRows)
private def box27686_15_gram1260_right : Option (Grid 12) := box27686_15_gram1260_rightRows.map Grid.ofRows
private theorem box27686_15_gram1260_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1260_run0 0 0 3 7 (75275052380290) true = box27686_15_gram1260_right := by decide +kernel

private def box27686_15_gram1261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1260_left.bind (run row27686Orientation.signs 6 0x3210213043a72173a3713270))).map Grid.toRows)
private def box27686_15_gram1261_run0 : Option (Grid 12) := box27686_15_gram1261_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1261_run0_eq : (box27686_15_gram1260_left.bind (run row27686Orientation.signs 6 0x3210213043a72173a3713270)) = box27686_15_gram1261_run0 := by decide +kernel

private theorem box27686_15_gram1261_run : box27686_15_gram1260_left.bind (run row27686Orientation.signs 6 0x3210213043a72173a3713270) = box27686_15_gram1261_run0 :=
  box27686_15_gram1261_run0_eq

private def box27686_15_gram1261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1261_run0 0 0 1 7 (-33254500174424) false).map Grid.toRows)
private def box27686_15_gram1261_left : Option (Grid 12) := box27686_15_gram1261_leftRows.map Grid.ofRows
private theorem box27686_15_gram1261_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1261_run0 0 0 1 7 (-33254500174424) false = box27686_15_gram1261_left := by decide +kernel

private def box27686_15_gram1261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1261_run0 0 0 1 7 (-33254500174424) true).map Grid.toRows)
private def box27686_15_gram1261_right : Option (Grid 12) := box27686_15_gram1261_rightRows.map Grid.ofRows
private theorem box27686_15_gram1261_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1261_run0 0 0 1 7 (-33254500174424) true = box27686_15_gram1261_right := by decide +kernel

private def box27686_15_gram1262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1261_left.bind (run row27686Orientation.signs 10 0x21734031327063209143a0726072537143717031))).map Grid.toRows)
private def box27686_15_gram1262_run0 : Option (Grid 12) := box27686_15_gram1262_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1262_run0_eq : (box27686_15_gram1261_left.bind (run row27686Orientation.signs 10 0x21734031327063209143a0726072537143717031)) = box27686_15_gram1262_run0 := by decide +kernel

private theorem box27686_15_gram1262_run : box27686_15_gram1261_left.bind (run row27686Orientation.signs 10 0x21734031327063209143a0726072537143717031) = box27686_15_gram1262_run0 :=
  box27686_15_gram1262_run0_eq

private def box27686_15_gram1262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1262_run0 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram1262_left : Option (Grid 12) := box27686_15_gram1262_leftRows.map Grid.ofRows
private theorem box27686_15_gram1262_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1262_run0 0 0 1 10 (125781897624851) false = box27686_15_gram1262_left := by decide +kernel

private def box27686_15_gram1262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1262_run0 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram1262_right : Option (Grid 12) := box27686_15_gram1262_rightRows.map Grid.ofRows
private theorem box27686_15_gram1262_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1262_run0 0 0 1 10 (125781897624851) true = box27686_15_gram1262_right := by decide +kernel

private def box27686_15_gram1263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1262_left.bind (run row27686Orientation.signs 32 0x826186b996b898b66175967186717621984096b861758621762184a0984061a59783827381738073975376539541a621984084a761a5a6539143635287a15471537143a787a380a3a2735273a07375a1a471a371))).map Grid.toRows)
private def box27686_15_gram1263_run0 : Option (Grid 12) := box27686_15_gram1263_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1263_run0_eq : (box27686_15_gram1262_left.bind (run row27686Orientation.signs 32 0x826186b996b898b66175967186717621984096b861758621762184a0984061a59783827381738073975376539541a621984084a761a5a6539143635287a15471537143a787a380a3a2735273a07375a1a471a371)) = box27686_15_gram1263_run0 := by decide +kernel

private def box27686_15_gram1263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1263_run0.bind (run row27686Orientation.signs 10 0x826186b996b898b66175967186717621984096b8))).map Grid.toRows)
private def box27686_15_gram1263_run32 : Option (Grid 12) := box27686_15_gram1263_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1263_run32_eq : (box27686_15_gram1263_run0.bind (run row27686Orientation.signs 10 0x826186b996b898b66175967186717621984096b8)) = box27686_15_gram1263_run32 := by decide +kernel

private theorem box27686_15_gram1263_run : box27686_15_gram1262_left.bind (run row27686Orientation.signs 42 0x826186b996b898b66175967186717621984096b861758621762184a0984061a59783827381738073975376539541a621984084a761a5a6539143635287a15471537143a787a380a3a2735273a07375a1a471a371) = box27686_15_gram1263_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x826186b996b898b66175967186717621984096b861758621762184a0984061a59783827381738073975376539541a621984084a761a5a6539143635287a15471537143a787a380a3a2735273a07375a1a471a371 box27686_15_gram1263_run0_eq (box27686_15_gram1263_run32_eq)

def box27686_15_gram1263 : Tree 12 := .close 42 0x826186b996b898b66175967186717621984096b861758621762184a0984061a59783827381738073975376539541a621984084a761a5a6539143635287a15471537143a787a380a3a2735273a07375a1a471a371
private theorem box27686_15_gram1263_checked : box27686_15_gram1263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1262_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1263_run (by decide +kernel)

private def box27686_15_gram1264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1262_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6617582a396718671762198a0a94061758073a05170515031762161a5a27382738173217350739753a65376539543635254715371954132a087a3a2735273a07387a175a1a471a371))).map Grid.toRows)
private def box27686_15_gram1264_run0 : Option (Grid 12) := box27686_15_gram1264_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1264_run0_eq : (box27686_15_gram1262_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6617582a396718671762198a0a94061758073a05170515031762161a5a27382738173217350739753a65376539543635254715371954132a087a3a2735273a07387a175a1a471a371)) = box27686_15_gram1264_run0 := by decide +kernel

private def box27686_15_gram1264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1264_run0.bind (run row27686Orientation.signs 10 0x81628132826186b996b898b6617582a396718671))).map Grid.toRows)
private def box27686_15_gram1264_run32 : Option (Grid 12) := box27686_15_gram1264_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1264_run32_eq : (box27686_15_gram1264_run0.bind (run row27686Orientation.signs 10 0x81628132826186b996b898b6617582a396718671)) = box27686_15_gram1264_run32 := by decide +kernel

private theorem box27686_15_gram1264_run : box27686_15_gram1262_right.bind (run row27686Orientation.signs 42 0x81628132826186b996b898b6617582a396718671762198a0a94061758073a05170515031762161a5a27382738173217350739753a65376539543635254715371954132a087a3a2735273a07387a175a1a471a371) = box27686_15_gram1264_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x81628132826186b996b898b6617582a396718671762198a0a94061758073a05170515031762161a5a27382738173217350739753a65376539543635254715371954132a087a3a2735273a07387a175a1a471a371 box27686_15_gram1264_run0_eq (box27686_15_gram1264_run32_eq)

def box27686_15_gram1264 : Tree 12 := .close 42 0x81628132826186b996b898b6617582a396718671762198a0a94061758073a05170515031762161a5a27382738173217350739753a65376539543635254715371954132a087a3a2735273a07387a175a1a471a371
private theorem box27686_15_gram1264_checked : box27686_15_gram1264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1262_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1264_run (by decide +kernel)

def box27686_15_gram1262 : Tree 12 := .split 10 0x21734031327063209143a0726072537143717031 1 10 (125781897624851) box27686_15_gram1263 box27686_15_gram1264
private theorem box27686_15_gram1262_checked : box27686_15_gram1262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1261_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1262_run box27686_15_gram1262_left_eq box27686_15_gram1262_right_eq box27686_15_gram1263_checked box27686_15_gram1264_checked

private def box27686_15_gram1265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1261_right.bind (run row27686Orientation.signs 32 0x967161757621213032106175a07276212130321061a59753a6537653635295419731403121306320321043a787a3a273527321739143607275a15471a371537143717031))).map Grid.toRows)
private def box27686_15_gram1265_run0 : Option (Grid 12) := box27686_15_gram1265_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1265_run0_eq : (box27686_15_gram1261_right.bind (run row27686Orientation.signs 32 0x967161757621213032106175a07276212130321061a59753a6537653635295419731403121306320321043a787a3a273527321739143607275a15471a371537143717031)) = box27686_15_gram1265_run0 := by decide +kernel

private def box27686_15_gram1265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1265_run0.bind (run row27686Orientation.signs 2 0x96716175))).map Grid.toRows)
private def box27686_15_gram1265_run32 : Option (Grid 12) := box27686_15_gram1265_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1265_run32_eq : (box27686_15_gram1265_run0.bind (run row27686Orientation.signs 2 0x96716175)) = box27686_15_gram1265_run32 := by decide +kernel

private theorem box27686_15_gram1265_run : box27686_15_gram1261_right.bind (run row27686Orientation.signs 34 0x967161757621213032106175a07276212130321061a59753a6537653635295419731403121306320321043a787a3a273527321739143607275a15471a371537143717031) = box27686_15_gram1265_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x967161757621213032106175a07276212130321061a59753a6537653635295419731403121306320321043a787a3a273527321739143607275a15471a371537143717031 box27686_15_gram1265_run0_eq (box27686_15_gram1265_run32_eq)

private def box27686_15_gram1265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1265_run32 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram1265_left : Option (Grid 12) := box27686_15_gram1265_leftRows.map Grid.ofRows
private theorem box27686_15_gram1265_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1265_run32 0 0 1 10 (125781897624851) false = box27686_15_gram1265_left := by decide +kernel

private def box27686_15_gram1265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1265_run32 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram1265_right : Option (Grid 12) := box27686_15_gram1265_rightRows.map Grid.ofRows
private theorem box27686_15_gram1265_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1265_run32 0 0 1 10 (125781897624851) true = box27686_15_gram1265_right := by decide +kernel

private def box27686_15_gram1266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1265_left.bind (run row27686Orientation.signs 32 0x409884a798b687a380a2a38287328671826196416490984086b996b898b66475827381738073605287a186715031984096b884a798b664a5967595745273817380735073975387a1a6718671647153719541984084a7617587a380a3a2738173a073807387a175a154a1a371))).map Grid.toRows)
private def box27686_15_gram1266_run0 : Option (Grid 12) := box27686_15_gram1266_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1266_run0_eq : (box27686_15_gram1265_left.bind (run row27686Orientation.signs 32 0x409884a798b687a380a2a38287328671826196416490984086b996b898b66475827381738073605287a186715031984096b884a798b664a5967595745273817380735073975387a1a6718671647153719541984084a7617587a380a3a2738173a073807387a175a154a1a371)) = box27686_15_gram1266_run0 := by decide +kernel

private def box27686_15_gram1266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1266_run0.bind (run row27686Orientation.signs 22 0x409884a798b687a380a2a38287328671826196416490984086b996b898b66475827381738073605287a18671))).map Grid.toRows)
private def box27686_15_gram1266_run32 : Option (Grid 12) := box27686_15_gram1266_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1266_run32_eq : (box27686_15_gram1266_run0.bind (run row27686Orientation.signs 22 0x409884a798b687a380a2a38287328671826196416490984086b996b898b66475827381738073605287a18671)) = box27686_15_gram1266_run32 := by decide +kernel

private theorem box27686_15_gram1266_run : box27686_15_gram1265_left.bind (run row27686Orientation.signs 54 0x409884a798b687a380a2a38287328671826196416490984086b996b898b66475827381738073605287a186715031984096b884a798b664a5967595745273817380735073975387a1a6718671647153719541984084a7617587a380a3a2738173a073807387a175a154a1a371) = box27686_15_gram1266_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x409884a798b687a380a2a38287328671826196416490984086b996b898b66475827381738073605287a186715031984096b884a798b664a5967595745273817380735073975387a1a6718671647153719541984084a7617587a380a3a2738173a073807387a175a154a1a371 box27686_15_gram1266_run0_eq (box27686_15_gram1266_run32_eq)

def box27686_15_gram1266 : Tree 12 := .close 54 0x409884a798b687a380a2a38287328671826196416490984086b996b898b66475827381738073605287a186715031984096b884a798b664a5967595745273817380735073975387a1a6718671647153719541984084a7617587a380a3a2738173a073807387a175a154a1a371
private theorem box27686_15_gram1266_checked : box27686_15_gram1266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1265_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1266_run (by decide +kernel)

private def box27686_15_gram1267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1265_right.bind (run row27686Orientation.signs 32 0x409884a798b686a59675957487a395a385a375a380a2a382a3728732a67182618541762132a08490a940984086b996b884a721a798b696756175957487a382a38573a2738173217380739753a372a07287a18671a051954197315031762132a09840213084a787a3a273827381732173a073807350739143a372a07253715341403132a043a7617587a3a273a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_15_gram1267_run0 : Option (Grid 12) := box27686_15_gram1267_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1267_run0_eq : (box27686_15_gram1265_right.bind (run row27686Orientation.signs 32 0x409884a798b686a59675957487a395a385a375a380a2a382a3728732a67182618541762132a08490a940984086b996b884a721a798b696756175957487a382a38573a2738173217380739753a372a07287a18671a051954197315031762132a09840213084a787a3a273827381732173a073807350739143a372a07253715341403132a043a7617587a3a273a07387a175a154a1a471a371)) = box27686_15_gram1267_run0 := by decide +kernel

private def box27686_15_gram1267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1267_run0.bind (run row27686Orientation.signs 32 0x409884a798b686a59675957487a395a385a375a380a2a382a3728732a67182618541762132a08490a940984086b996b884a721a798b696756175957487a382a38573a2738173217380739753a372a07287a18671a0519541))).map Grid.toRows)
private def box27686_15_gram1267_run32 : Option (Grid 12) := box27686_15_gram1267_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1267_run32_eq : (box27686_15_gram1267_run0.bind (run row27686Orientation.signs 32 0x409884a798b686a59675957487a395a385a375a380a2a382a3728732a67182618541762132a08490a940984086b996b884a721a798b696756175957487a382a38573a2738173217380739753a372a07287a18671a0519541)) = box27686_15_gram1267_run32 := by decide +kernel

private def box27686_15_gram1267_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1267_run32.bind (run row27686Orientation.signs 12 0x409884a798b686a59675957487a395a385a375a380a2a382))).map Grid.toRows)
private def box27686_15_gram1267_run64 : Option (Grid 12) := box27686_15_gram1267_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1267_run64_eq : (box27686_15_gram1267_run32.bind (run row27686Orientation.signs 12 0x409884a798b686a59675957487a395a385a375a380a2a382)) = box27686_15_gram1267_run64 := by decide +kernel

private theorem box27686_15_gram1267_run : box27686_15_gram1265_right.bind (run row27686Orientation.signs 76 0x409884a798b686a59675957487a395a385a375a380a2a382a3728732a67182618541762132a08490a940984086b996b884a721a798b696756175957487a382a38573a2738173217380739753a372a07287a18671a051954197315031762132a09840213084a787a3a273827381732173a073807350739143a372a07253715341403132a043a7617587a3a273a07387a175a154a1a471a371) = box27686_15_gram1267_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x409884a798b686a59675957487a395a385a375a380a2a382a3728732a67182618541762132a08490a940984086b996b884a721a798b696756175957487a382a38573a2738173217380739753a372a07287a18671a051954197315031762132a09840213084a787a3a273827381732173a073807350739143a372a07253715341403132a043a7617587a3a273a07387a175a154a1a471a371 box27686_15_gram1267_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x409884a798b686a59675957487a395a385a375a380a2a382a3728732a67182618541762132a08490a940984086b996b884a721a798b696756175957487a382a38573a2738173217380739753a372a07287a18671a0519541 box27686_15_gram1267_run32_eq (box27686_15_gram1267_run64_eq))

def box27686_15_gram1267 : Tree 12 := .close 76 0x409884a798b686a59675957487a395a385a375a380a2a382a3728732a67182618541762132a08490a940984086b996b884a721a798b696756175957487a382a38573a2738173217380739753a372a07287a18671a051954197315031762132a09840213084a787a3a273827381732173a073807350739143a372a07253715341403132a043a7617587a3a273a07387a175a154a1a471a371
private theorem box27686_15_gram1267_checked : box27686_15_gram1267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1265_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1267_run (by decide +kernel)

def box27686_15_gram1265 : Tree 12 := .split 34 0x967161757621213032106175a07276212130321061a59753a6537653635295419731403121306320321043a787a3a273527321739143607275a15471a371537143717031 1 10 (125781897624851) box27686_15_gram1266 box27686_15_gram1267
private theorem box27686_15_gram1265_checked : box27686_15_gram1265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1261_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1265_run box27686_15_gram1265_left_eq box27686_15_gram1265_right_eq box27686_15_gram1266_checked box27686_15_gram1267_checked

def box27686_15_gram1261 : Tree 12 := .split 6 0x3210213043a72173a3713270 1 7 (-33254500174424) box27686_15_gram1262 box27686_15_gram1265
private theorem box27686_15_gram1261_checked : box27686_15_gram1261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1260_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1261_run box27686_15_gram1261_left_eq box27686_15_gram1261_right_eq box27686_15_gram1262_checked box27686_15_gram1265_checked

private def box27686_15_gram1268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1260_right.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_15_gram1268_run0 : Option (Grid 12) := box27686_15_gram1268_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1268_run0_eq : (box27686_15_gram1260_right.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_15_gram1268_run0 := by decide +kernel

private theorem box27686_15_gram1268_run : box27686_15_gram1260_right.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_15_gram1268_run0 :=
  box27686_15_gram1268_run0_eq

private def box27686_15_gram1268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1268_run0 0 0 1 7 (-33254500174424) false).map Grid.toRows)
private def box27686_15_gram1268_left : Option (Grid 12) := box27686_15_gram1268_leftRows.map Grid.ofRows
private theorem box27686_15_gram1268_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1268_run0 0 0 1 7 (-33254500174424) false = box27686_15_gram1268_left := by decide +kernel

private def box27686_15_gram1268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1268_run0 0 0 1 7 (-33254500174424) true).map Grid.toRows)
private def box27686_15_gram1268_right : Option (Grid 12) := box27686_15_gram1268_rightRows.map Grid.ofRows
private theorem box27686_15_gram1268_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1268_run0 0 0 1 7 (-33254500174424) true = box27686_15_gram1268_right := by decide +kernel

private def box27686_15_gram1269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1268_left.bind (run row27686Orientation.signs 9 0x6320403132709143a0726072537143717031))).map Grid.toRows)
private def box27686_15_gram1269_run0 : Option (Grid 12) := box27686_15_gram1269_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1269_run0_eq : (box27686_15_gram1268_left.bind (run row27686Orientation.signs 9 0x6320403132709143a0726072537143717031)) = box27686_15_gram1269_run0 := by decide +kernel

private theorem box27686_15_gram1269_run : box27686_15_gram1268_left.bind (run row27686Orientation.signs 9 0x6320403132709143a0726072537143717031) = box27686_15_gram1269_run0 :=
  box27686_15_gram1269_run0_eq

private def box27686_15_gram1269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1269_run0 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram1269_left : Option (Grid 12) := box27686_15_gram1269_leftRows.map Grid.ofRows
private theorem box27686_15_gram1269_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1269_run0 0 0 1 10 (125781897624851) false = box27686_15_gram1269_left := by decide +kernel

private def box27686_15_gram1269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1269_run0 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram1269_right : Option (Grid 12) := box27686_15_gram1269_rightRows.map Grid.ofRows
private theorem box27686_15_gram1269_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1269_run0 0 0 1 10 (125781897624851) true = box27686_15_gram1269_right := by decide +kernel

private def box27686_15_gram1270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1269_left.bind (run row27686Orientation.signs 32 0x98b696718671762186b996b8617596718671762161a5a62161a5a62161a5a62161a5a62161a5a62161a5a65376536352984063209783a27352732173807387a184a184a0327084938193a051705150319840807350739753914353719541403184a743a787a387a175a154a1a471a371))).map Grid.toRows)
private def box27686_15_gram1270_run0 : Option (Grid 12) := box27686_15_gram1270_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1270_run0_eq : (box27686_15_gram1269_left.bind (run row27686Orientation.signs 32 0x98b696718671762186b996b8617596718671762161a5a62161a5a62161a5a62161a5a62161a5a62161a5a65376536352984063209783a27352732173807387a184a184a0327084938193a051705150319840807350739753914353719541403184a743a787a387a175a154a1a471a371)) = box27686_15_gram1270_run0 := by decide +kernel

private def box27686_15_gram1270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1270_run0.bind (run row27686Orientation.signs 24 0x98b696718671762186b996b8617596718671762161a5a62161a5a62161a5a62161a5a62161a5a62161a5a65376536352))).map Grid.toRows)
private def box27686_15_gram1270_run32 : Option (Grid 12) := box27686_15_gram1270_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1270_run32_eq : (box27686_15_gram1270_run0.bind (run row27686Orientation.signs 24 0x98b696718671762186b996b8617596718671762161a5a62161a5a62161a5a62161a5a62161a5a62161a5a65376536352)) = box27686_15_gram1270_run32 := by decide +kernel

private theorem box27686_15_gram1270_run : box27686_15_gram1269_left.bind (run row27686Orientation.signs 56 0x98b696718671762186b996b8617596718671762161a5a62161a5a62161a5a62161a5a62161a5a62161a5a65376536352984063209783a27352732173807387a184a184a0327084938193a051705150319840807350739753914353719541403184a743a787a387a175a154a1a471a371) = box27686_15_gram1270_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x98b696718671762186b996b8617596718671762161a5a62161a5a62161a5a62161a5a62161a5a62161a5a65376536352984063209783a27352732173807387a184a184a0327084938193a051705150319840807350739753914353719541403184a743a787a387a175a154a1a471a371 box27686_15_gram1270_run0_eq (box27686_15_gram1270_run32_eq)

def box27686_15_gram1270 : Tree 12 := .close 56 0x98b696718671762186b996b8617596718671762161a5a62161a5a62161a5a62161a5a62161a5a62161a5a65376536352984063209783a27352732173807387a184a184a0327084938193a051705150319840807350739753914353719541403184a743a787a387a175a154a1a471a371
private theorem box27686_15_gram1270_checked : box27686_15_gram1270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1269_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1270_run (by decide +kernel)

private def box27686_15_gram1271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1269_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617582a38193a273217396718671762198a032a0a94097406175a0515031762121a761a5a273827381732173807350739753a653765363525371954132a087a3a2735273a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_15_gram1271_run0 : Option (Grid 12) := box27686_15_gram1271_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1271_run0_eq : (box27686_15_gram1269_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617582a38193a273217396718671762198a032a0a94097406175a0515031762121a761a5a273827381732173807350739753a653765363525371954132a087a3a2735273a07387a175a154a1a471a371)) = box27686_15_gram1271_run0 := by decide +kernel

private def box27686_15_gram1271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1271_run0.bind (run row27686Orientation.signs 12 0x826186b996b898b6617582a38193a2732173967186717621))).map Grid.toRows)
private def box27686_15_gram1271_run32 : Option (Grid 12) := box27686_15_gram1271_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1271_run32_eq : (box27686_15_gram1271_run0.bind (run row27686Orientation.signs 12 0x826186b996b898b6617582a38193a2732173967186717621)) = box27686_15_gram1271_run32 := by decide +kernel

private theorem box27686_15_gram1271_run : box27686_15_gram1269_right.bind (run row27686Orientation.signs 44 0x826186b996b898b6617582a38193a273217396718671762198a032a0a94097406175a0515031762121a761a5a273827381732173807350739753a653765363525371954132a087a3a2735273a07387a175a154a1a471a371) = box27686_15_gram1271_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x826186b996b898b6617582a38193a273217396718671762198a032a0a94097406175a0515031762121a761a5a273827381732173807350739753a653765363525371954132a087a3a2735273a07387a175a154a1a471a371 box27686_15_gram1271_run0_eq (box27686_15_gram1271_run32_eq)

def box27686_15_gram1271 : Tree 12 := .close 44 0x826186b996b898b6617582a38193a273217396718671762198a032a0a94097406175a0515031762121a761a5a273827381732173807350739753a653765363525371954132a087a3a2735273a07387a175a154a1a471a371
private theorem box27686_15_gram1271_checked : box27686_15_gram1271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1269_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1271_run (by decide +kernel)

def box27686_15_gram1269 : Tree 12 := .split 9 0x6320403132709143a0726072537143717031 1 10 (125781897624851) box27686_15_gram1270 box27686_15_gram1271
private theorem box27686_15_gram1269_checked : box27686_15_gram1269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1268_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1269_run box27686_15_gram1269_left_eq box27686_15_gram1269_right_eq box27686_15_gram1270_checked box27686_15_gram1271_checked

private def box27686_15_gram1272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1268_right.bind (run row27686Orientation.signs 29 0x635232a0a27382735273217332a0a273a07232a097406320a2739143537195414031327043a787a3a073a072607275a15471a371437176517031))).map Grid.toRows)
private def box27686_15_gram1272_run0 : Option (Grid 12) := box27686_15_gram1272_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1272_run0_eq : (box27686_15_gram1268_right.bind (run row27686Orientation.signs 29 0x635232a0a27382735273217332a0a273a07232a097406320a2739143537195414031327043a787a3a073a072607275a15471a371437176517031)) = box27686_15_gram1272_run0 := by decide +kernel

private theorem box27686_15_gram1272_run : box27686_15_gram1268_right.bind (run row27686Orientation.signs 29 0x635232a0a27382735273217332a0a273a07232a097406320a2739143537195414031327043a787a3a073a072607275a15471a371437176517031) = box27686_15_gram1272_run0 :=
  box27686_15_gram1272_run0_eq

private def box27686_15_gram1272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1272_run0 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram1272_left : Option (Grid 12) := box27686_15_gram1272_leftRows.map Grid.ofRows
private theorem box27686_15_gram1272_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1272_run0 0 0 1 10 (125781897624851) false = box27686_15_gram1272_left := by decide +kernel

private def box27686_15_gram1272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1272_run0 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram1272_right : Option (Grid 12) := box27686_15_gram1272_rightRows.map Grid.ofRows
private theorem box27686_15_gram1272_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1272_run0 0 0 1 10 (125781897624851) true = box27686_15_gram1272_right := by decide +kernel

private def box27686_15_gram1273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1272_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867163717621984086b996b884a798b6967561758173217387a196718671762132a0984021a76175762184a084a761a5a27381732173807397537653a07253719541a62132a061a587a3a273a073a65387a175a154a1a371))).map Grid.toRows)
private def box27686_15_gram1273_run0 : Option (Grid 12) := box27686_15_gram1273_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1273_run0_eq : (box27686_15_gram1272_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867163717621984086b996b884a798b6967561758173217387a196718671762132a0984021a76175762184a084a761a5a27381732173807397537653a07253719541a62132a061a587a3a273a073a65387a175a154a1a371)) = box27686_15_gram1273_run0 := by decide +kernel

private def box27686_15_gram1273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1273_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b69675867163717621984086b996b884a798b69675617581732173))).map Grid.toRows)
private def box27686_15_gram1273_run32 : Option (Grid 12) := box27686_15_gram1273_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1273_run32_eq : (box27686_15_gram1273_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b69675867163717621984086b996b884a798b69675617581732173)) = box27686_15_gram1273_run32 := by decide +kernel

private theorem box27686_15_gram1273_run : box27686_15_gram1272_left.bind (run row27686Orientation.signs 49 0x63b996b8b39898b69675867163717621984086b996b884a798b6967561758173217387a196718671762132a0984021a76175762184a084a761a5a27381732173807397537653a07253719541a62132a061a587a3a273a073a65387a175a154a1a371) = box27686_15_gram1273_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x63b996b8b39898b69675867163717621984086b996b884a798b6967561758173217387a196718671762132a0984021a76175762184a084a761a5a27381732173807397537653a07253719541a62132a061a587a3a273a073a65387a175a154a1a371 box27686_15_gram1273_run0_eq (box27686_15_gram1273_run32_eq)

def box27686_15_gram1273 : Tree 12 := .close 49 0x63b996b8b39898b69675867163717621984086b996b884a798b6967561758173217387a196718671762132a0984021a76175762184a084a761a5a27381732173807397537653a07253719541a62132a061a587a3a273a073a65387a175a154a1a371
private theorem box27686_15_gram1273_checked : box27686_15_gram1273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1272_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1273_run (by decide +kernel)

private def box27686_15_gram1274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1272_right.bind (run row27686Orientation.signs 32 0xa382a37282612130321086b996b821a798b696758675617587a385a382a38573a27381739753a3725371a2719541854153418621762198a032a0a94095402130321084a732a721a761a587a380a3a273a0735073a65387a175a154a180a150a1a471a371))).map Grid.toRows)
private def box27686_15_gram1274_run0 : Option (Grid 12) := box27686_15_gram1274_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1274_run0_eq : (box27686_15_gram1272_right.bind (run row27686Orientation.signs 32 0xa382a37282612130321086b996b821a798b696758675617587a385a382a38573a27381739753a3725371a2719541854153418621762198a032a0a94095402130321084a732a721a761a587a380a3a273a0735073a65387a175a154a180a150a1a471a371)) = box27686_15_gram1274_run0 := by decide +kernel

private def box27686_15_gram1274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1274_run0.bind (run row27686Orientation.signs 18 0xa382a37282612130321086b996b821a798b696758675617587a385a382a38573a2738173))).map Grid.toRows)
private def box27686_15_gram1274_run32 : Option (Grid 12) := box27686_15_gram1274_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1274_run32_eq : (box27686_15_gram1274_run0.bind (run row27686Orientation.signs 18 0xa382a37282612130321086b996b821a798b696758675617587a385a382a38573a2738173)) = box27686_15_gram1274_run32 := by decide +kernel

private theorem box27686_15_gram1274_run : box27686_15_gram1272_right.bind (run row27686Orientation.signs 50 0xa382a37282612130321086b996b821a798b696758675617587a385a382a38573a27381739753a3725371a2719541854153418621762198a032a0a94095402130321084a732a721a761a587a380a3a273a0735073a65387a175a154a180a150a1a471a371) = box27686_15_gram1274_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xa382a37282612130321086b996b821a798b696758675617587a385a382a38573a27381739753a3725371a2719541854153418621762198a032a0a94095402130321084a732a721a761a587a380a3a273a0735073a65387a175a154a180a150a1a471a371 box27686_15_gram1274_run0_eq (box27686_15_gram1274_run32_eq)

def box27686_15_gram1274 : Tree 12 := .close 50 0xa382a37282612130321086b996b821a798b696758675617587a385a382a38573a27381739753a3725371a2719541854153418621762198a032a0a94095402130321084a732a721a761a587a380a3a273a0735073a65387a175a154a180a150a1a471a371
private theorem box27686_15_gram1274_checked : box27686_15_gram1274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1272_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1274_run (by decide +kernel)

def box27686_15_gram1272 : Tree 12 := .split 29 0x635232a0a27382735273217332a0a273a07232a097406320a2739143537195414031327043a787a3a073a072607275a15471a371437176517031 1 10 (125781897624851) box27686_15_gram1273 box27686_15_gram1274
private theorem box27686_15_gram1272_checked : box27686_15_gram1272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1268_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1272_run box27686_15_gram1272_left_eq box27686_15_gram1272_right_eq box27686_15_gram1273_checked box27686_15_gram1274_checked

def box27686_15_gram1268 : Tree 12 := .split 2 0x43a7a371 1 7 (-33254500174424) box27686_15_gram1269 box27686_15_gram1272
private theorem box27686_15_gram1268_checked : box27686_15_gram1268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1260_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1268_run box27686_15_gram1268_left_eq box27686_15_gram1268_right_eq box27686_15_gram1269_checked box27686_15_gram1272_checked

def box27686_15_gram1260 : Tree 12 := .split 3 0x75a154a1a471 3 7 (75275052380290) box27686_15_gram1261 box27686_15_gram1268
private theorem box27686_15_gram1260_checked : box27686_15_gram1260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1259_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1260_run box27686_15_gram1260_left_eq box27686_15_gram1260_right_eq box27686_15_gram1261_checked box27686_15_gram1268_checked

private def box27686_15_gram1275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1259_right.bind (run row27686Orientation.signs 26 0x21a7a2732130321021a7a2732130321021a7a2732130321021a7a273213032a0a27332a0a03182a761a5a27387a175a1a471a371))).map Grid.toRows)
private def box27686_15_gram1275_run0 : Option (Grid 12) := box27686_15_gram1275_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1275_run0_eq : (box27686_15_gram1259_right.bind (run row27686Orientation.signs 26 0x21a7a2732130321021a7a2732130321021a7a2732130321021a7a273213032a0a27332a0a03182a761a5a27387a175a1a471a371)) = box27686_15_gram1275_run0 := by decide +kernel

private theorem box27686_15_gram1275_run : box27686_15_gram1259_right.bind (run row27686Orientation.signs 26 0x21a7a2732130321021a7a2732130321021a7a2732130321021a7a273213032a0a27332a0a03182a761a5a27387a175a1a471a371) = box27686_15_gram1275_run0 :=
  box27686_15_gram1275_run0_eq

private def box27686_15_gram1275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1275_run0 0 0 3 7 (75275052380290) false).map Grid.toRows)
private def box27686_15_gram1275_left : Option (Grid 12) := box27686_15_gram1275_leftRows.map Grid.ofRows
private theorem box27686_15_gram1275_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1275_run0 0 0 3 7 (75275052380290) false = box27686_15_gram1275_left := by decide +kernel

private def box27686_15_gram1275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1275_run0 0 0 3 7 (75275052380290) true).map Grid.toRows)
private def box27686_15_gram1275_right : Option (Grid 12) := box27686_15_gram1275_rightRows.map Grid.ofRows
private theorem box27686_15_gram1275_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1275_run0 0 0 3 7 (75275052380290) true = box27686_15_gram1275_right := by decide +kernel

private def box27686_15_gram1276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1275_left.bind (run row27686Orientation.signs 13 0x43a7a273a07332a06320607276536372a072a371537170313210))).map Grid.toRows)
private def box27686_15_gram1276_run0 : Option (Grid 12) := box27686_15_gram1276_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1276_run0_eq : (box27686_15_gram1275_left.bind (run row27686Orientation.signs 13 0x43a7a273a07332a06320607276536372a072a371537170313210)) = box27686_15_gram1276_run0 := by decide +kernel

private theorem box27686_15_gram1276_run : box27686_15_gram1275_left.bind (run row27686Orientation.signs 13 0x43a7a273a07332a06320607276536372a072a371537170313210) = box27686_15_gram1276_run0 :=
  box27686_15_gram1276_run0_eq

private def box27686_15_gram1276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1276_run0 0 0 1 7 (-33254500174424) false).map Grid.toRows)
private def box27686_15_gram1276_left : Option (Grid 12) := box27686_15_gram1276_leftRows.map Grid.ofRows
private theorem box27686_15_gram1276_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1276_run0 0 0 1 7 (-33254500174424) false = box27686_15_gram1276_left := by decide +kernel

private def box27686_15_gram1276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1276_run0 0 0 1 7 (-33254500174424) true).map Grid.toRows)
private def box27686_15_gram1276_right : Option (Grid 12) := box27686_15_gram1276_rightRows.map Grid.ofRows
private theorem box27686_15_gram1276_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1276_run0 0 0 1 7 (-33254500174424) true = box27686_15_gram1276_right := by decide +kernel

private def box27686_15_gram1277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1276_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632132a0984084a721a7617587a375a382a3a273827381732173a0738073a372762132a021a761a587a3a2732173a073a6537653a372635253419731403132a0a2735273a0739143a372a07275a15471a37153714371703132a0))).map Grid.toRows)
private def box27686_15_gram1277_run0 : Option (Grid 12) := box27686_15_gram1277_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1277_run0_eq : (box27686_15_gram1276_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632132a0984084a721a7617587a375a382a3a273827381732173a0738073a372762132a021a761a587a3a2732173a073a6537653a372635253419731403132a0a2735273a0739143a372a07275a15471a37153714371703132a0)) = box27686_15_gram1277_run0 := by decide +kernel

private def box27686_15_gram1277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1277_run0.bind (run row27686Orientation.signs 20 0x63b996b8b39898b6967186217621632132a0984084a721a7617587a375a382a3a273827381732173))).map Grid.toRows)
private def box27686_15_gram1277_run32 : Option (Grid 12) := box27686_15_gram1277_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1277_run32_eq : (box27686_15_gram1277_run0.bind (run row27686Orientation.signs 20 0x63b996b8b39898b6967186217621632132a0984084a721a7617587a375a382a3a273827381732173)) = box27686_15_gram1277_run32 := by decide +kernel

private theorem box27686_15_gram1277_run : box27686_15_gram1276_left.bind (run row27686Orientation.signs 52 0x63b996b8b39898b6967186217621632132a0984084a721a7617587a375a382a3a273827381732173a0738073a372762132a021a761a587a3a2732173a073a6537653a372635253419731403132a0a2735273a0739143a372a07275a15471a37153714371703132a0) = box27686_15_gram1277_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x63b996b8b39898b6967186217621632132a0984084a721a7617587a375a382a3a273827381732173a0738073a372762132a021a761a587a3a2732173a073a6537653a372635253419731403132a0a2735273a0739143a372a07275a15471a37153714371703132a0 box27686_15_gram1277_run0_eq (box27686_15_gram1277_run32_eq)

def box27686_15_gram1277 : Tree 12 := .close 52 0x63b996b8b39898b6967186217621632132a0984084a721a7617587a375a382a3a273827381732173a0738073a372762132a021a761a587a3a2732173a073a6537653a372635253419731403132a0a2735273a0739143a372a07275a15471a37153714371703132a0
private theorem box27686_15_gram1277_checked : box27686_15_gram1277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1276_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1277_run (by decide +kernel)

private def box27686_15_gram1278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1276_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a37132a0))).map Grid.toRows)
private def box27686_15_gram1278_run0 : Option (Grid 12) := box27686_15_gram1278_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1278_run0_eq : (box27686_15_gram1276_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a37132a0)) = box27686_15_gram1278_run0 := by decide +kernel

private theorem box27686_15_gram1278_run : box27686_15_gram1276_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a37132a0) = box27686_15_gram1278_run0 :=
  box27686_15_gram1278_run0_eq

def box27686_15_gram1278 : Tree 12 := .close 6 0x312032a721a7a273a37132a0
private theorem box27686_15_gram1278_checked : box27686_15_gram1278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1276_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1278_run (by decide +kernel)

def box27686_15_gram1276 : Tree 12 := .split 13 0x43a7a273a07332a06320607276536372a072a371537170313210 1 7 (-33254500174424) box27686_15_gram1277 box27686_15_gram1278
private theorem box27686_15_gram1276_checked : box27686_15_gram1276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1275_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1276_run box27686_15_gram1276_left_eq box27686_15_gram1276_right_eq box27686_15_gram1277_checked box27686_15_gram1278_checked

private def box27686_15_gram1279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1275_right.bind (run row27686Orientation.signs 32 0x218681a561a5867587a385a375a382a38573a273a672a37286217621a32182a02130321032a721a761a587a380a3a273a372a621a3212130321021a7a273a37232a02130321032a721a7a273a073a072a371703121303210))).map Grid.toRows)
private def box27686_15_gram1279_run0 : Option (Grid 12) := box27686_15_gram1279_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1279_run0_eq : (box27686_15_gram1275_right.bind (run row27686Orientation.signs 32 0x218681a561a5867587a385a375a382a38573a273a672a37286217621a32182a02130321032a721a761a587a380a3a273a372a621a3212130321021a7a273a37232a02130321032a721a7a273a073a072a371703121303210)) = box27686_15_gram1279_run0 := by decide +kernel

private def box27686_15_gram1279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1279_run0.bind (run row27686Orientation.signs 12 0x218681a561a5867587a385a375a382a38573a273a672a372))).map Grid.toRows)
private def box27686_15_gram1279_run32 : Option (Grid 12) := box27686_15_gram1279_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1279_run32_eq : (box27686_15_gram1279_run0.bind (run row27686Orientation.signs 12 0x218681a561a5867587a385a375a382a38573a273a672a372)) = box27686_15_gram1279_run32 := by decide +kernel

private theorem box27686_15_gram1279_run : box27686_15_gram1275_right.bind (run row27686Orientation.signs 44 0x218681a561a5867587a385a375a382a38573a273a672a37286217621a32182a02130321032a721a761a587a380a3a273a372a621a3212130321021a7a273a37232a02130321032a721a7a273a073a072a371703121303210) = box27686_15_gram1279_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x218681a561a5867587a385a375a382a38573a273a672a37286217621a32182a02130321032a721a761a587a380a3a273a372a621a3212130321021a7a273a37232a02130321032a721a7a273a073a072a371703121303210 box27686_15_gram1279_run0_eq (box27686_15_gram1279_run32_eq)

def box27686_15_gram1279 : Tree 12 := .close 44 0x218681a561a5867587a385a375a382a38573a273a672a37286217621a32182a02130321032a721a761a587a380a3a273a372a621a3212130321021a7a273a37232a02130321032a721a7a273a073a072a371703121303210
private theorem box27686_15_gram1279_checked : box27686_15_gram1279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1275_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1279_run (by decide +kernel)

def box27686_15_gram1275 : Tree 12 := .split 26 0x21a7a2732130321021a7a2732130321021a7a2732130321021a7a273213032a0a27332a0a03182a761a5a27387a175a1a471a371 3 7 (75275052380290) box27686_15_gram1276 box27686_15_gram1279
private theorem box27686_15_gram1275_checked : box27686_15_gram1275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1259_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1275_run box27686_15_gram1275_left_eq box27686_15_gram1275_right_eq box27686_15_gram1276_checked box27686_15_gram1279_checked

def box27686_15_gram1259 : Tree 12 := .split 2 0xa0727031 1 10 (137347822306155) box27686_15_gram1260 box27686_15_gram1275
theorem box27686_15_gram1259_checked : box27686_15_gram1259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1215_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1259_run box27686_15_gram1259_left_eq box27686_15_gram1259_right_eq box27686_15_gram1260_checked box27686_15_gram1275_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
